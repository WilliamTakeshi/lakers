use super::*;

#[hax_lib::ensures(|_| true)]
fn is_valid_ead_value(value: &[u8]) -> bool {
    if value.is_empty() {
        true
    } else {
        let mut decoder = CBORDecoder::new(value);
        decoder.bytes().is_ok() && decoder.finished()
    }
}

/// An owned EAD item.
#[cfg_attr(feature = "python-bindings", pyclass(from_py_object))]
#[derive(Clone, Debug)]
pub struct EADItem {
    /// EAD label of the item
    pub(crate) label: u16,
    pub(crate) is_critical: bool,
    /// Beware that the buffer contains a *CBOR encoded* byte string.
    ///
    /// It is a type invariant that any data in here is either empty or contains exactly one CBOR
    /// item.
    pub(crate) value: EADBuffer,
}

#[hax_lib::attributes]
impl EADItem {
    #[hax_lib::ensures(|_| true)]
    pub fn invariant(&self) -> bool {
        self.value.invariant() && is_valid_ead_value(self.value.as_slice())
    }

    #[hax_lib::ensures(|r| r.invariant())]
    pub fn new() -> Self {
        EADItem {
            label: 0,
            is_critical: false,
            value: EADBuffer::new(),
        }
    }

    #[hax_lib::ensures(|r| match r {
        Ok(item) => item.invariant(),
        Err(_) => true,
    })]
    pub fn new_full(
        label: u16,
        is_critical: bool,
        value_bytes: Option<&[u8]>,
    ) -> Result<Self, LakeBufferError> {
        let mut value = LakeBuffer::new();
        if let Some(value_bytes) = value_bytes {
            let mut head = CBOR_MAJOR_BYTE_STRING;
            if value_bytes.len() <= 23 {
                head |= value_bytes.len() as u8;
                value.push(head).unwrap();
            } else if value_bytes.len() <= u8::MAX.into() {
                head |= 24;
                value.push(head).unwrap();
                value.push(value_bytes.len() as u8).unwrap();
            } else if value_bytes.len() <= u16::MAX.into() {
                head |= 25;
                value.push(head).unwrap();
                value
                    .extend_from_slice(&(value_bytes.len() as u16).to_be_bytes())
                    .unwrap();
            } else {
                // EAD items do not grow beyond 64k
                return Err(LakeBufferError::SliceTooLong);
            }
            value.extend_from_slice(value_bytes)?;
        };
        let item = EADItem {
            label,
            is_critical,
            value,
        };
        if !item.invariant() {
            return Err(LakeBufferError::SliceTooLong);
        }
        Ok(item)
    }

    /// The content of the CBOR byte string that is the EAD item's value, if any.
    #[track_caller]
    #[hax_lib::requires(self.invariant())]
    #[hax_lib::ensures(|_| true)]
    pub fn value_bytes(&self) -> Option<&[u8]> {
        let slice = self.value.as_slice();
        if slice.is_empty() {
            // This is a weird ambiguity case in the current storage format of EADItem, allowing
            // "no data" to be either None or Some([])
            return None;
        }
        let mut decoder = CBORDecoder::new(slice);
        let bytes = decoder
            .bytes()
            .expect("The value being CBOR bytes is an implicit invariant of the type");
        debug_assert!(decoder.finished());
        Some(bytes)
    }

    /// The encoded CBOR byte string that represents the value (or empty)
    ///
    /// This API may easily go away after a transition period if `EADItem` stops storing the
    /// encoded value.
    #[track_caller]
    #[hax_lib::requires(self.invariant())]
    #[hax_lib::ensures(|_| true)]
    fn value_encoded(&self) -> &[u8] {
        // Compute the value just to check the type invariant
        #[cfg(debug_assertions)]
        self.value_bytes();
        self.value.as_slice()
    }

    #[hax_lib::requires(self.invariant())]
    #[hax_lib::ensures(|r| match r {
        Ok(b) => b.invariant(),
        Err(_) => true,
    })]
    pub fn encode(&self) -> Result<EADBuffer, LAKEError> {
        let mut output = LakeBuffer::new();

        let argument_value = if self.is_critical {
            // We can express "critical padding" in the type, but that'll be just normal padding.
            self.label.saturating_sub(1)
        } else {
            self.label
        };
        let head = if self.is_critical {
            CBOR_MAJOR_NEGATIVE
        } else {
            CBOR_MAJOR_UNSIGNED
        };
        if argument_value <= 23 {
            output
                .push(head | argument_value as u8)
                .map_err(|_| LAKEError::EadTooLongError)?;
        } else if argument_value <= u8::MAX as _ {
            output
                .push(head | 24)
                .map_err(|_| LAKEError::EadTooLongError)?;
            output
                .push(argument_value as u8)
                .map_err(|_| LAKEError::EadTooLongError)?;
        } else {
            output
                .push(head | 25)
                .map_err(|_| LAKEError::EadTooLongError)?;
            output
                .extend_from_slice(&argument_value.to_be_bytes())
                .map_err(|_| LAKEError::EadTooLongError)?;
        }

        // encode value (may be empty slice)
        let ead_1_value = &self.value_encoded();
        output
            .extend_from_slice(ead_1_value)
            .map_err(|_| LAKEError::EadTooLongError)?;

        Ok(output)
    }
}

#[cfg_attr(feature = "python-bindings", pymethods)]
#[hax_lib::attributes]
impl EADItem {
    #[hax_lib::ensures(|_| true)]
    pub fn label(&self) -> u16 {
        self.label
    }

    #[hax_lib::ensures(|_| true)]
    pub fn is_critical(&self) -> bool {
        self.is_critical
    }

    #[cfg(feature = "python-bindings")]
    #[new]
    #[pyo3(signature = (label, is_critical, value=None))]
    fn new_py(label: u16, is_critical: bool, value: Option<Vec<u8>>) -> Self {
        Self::new_full(
            label,
            is_critical,
            value.as_ref().map(|value| value.as_slice()),
        )
        .expect("EAD item too long to store")
    }

    #[cfg(feature = "python-bindings")]
    #[pyo3(name = "value")]
    fn value_py<'a>(&self, py: Python<'a>) -> Option<Bound<'a, pyo3::types::PyBytes>> {
        self.value_bytes()
            .as_ref()
            .map(|v| pyo3::types::PyBytes::new(py, v))
    }

    #[cfg(feature = "python-bindings")]
    pub fn __repr__(&self) -> String {
        let crit = if self.is_critical {
            "critical"
        } else {
            "not critical"
        };
        if let Some(value) = self.value_bytes().as_ref() {
            if value.len() > 5 {
                format!(
                    "<EADItem label={}, {}, value {:?}… ({} byte)>",
                    self.label,
                    crit,
                    &value[..5],
                    value.len()
                )
            } else {
                format!(
                    "<EADItem label={}, {}, value {:?}>",
                    self.label, crit, value
                )
            }
        } else {
            format!("<EADItem label={}, {}, no value>", self.label, crit)
        }
    }
}

/// An owned list of External Authorization Data.
///
/// Internally, this is stored as an array of options. This eases the typical operations of one
/// application "taking" out an option until all critical options are gone. This makes pushing an
/// O(n) operation, but that doesn't matter a lot when N is typically 4.
#[derive(Clone, Debug)]
pub struct EadItems {
    pub(crate) items: [Option<EADItem>; MAX_EAD_ITEMS],
}

// TODO: go back to `self.items.iter().filter_map(Option::as_ref)` once Aeneas supports
// higher-ranked fn pointer types and loop-carried shared borrows.
pub struct EadItemsIter<'a> {
    items: &'a [Option<EADItem>; MAX_EAD_ITEMS],
    pos: usize,
}

#[hax_lib::attributes]
impl<'a> Iterator for EadItemsIter<'a> {
    type Item = &'a EADItem;

    #[hax_lib::ensures(|_| true)]
    fn next(&mut self) -> Option<Self::Item> {
        while self.pos < MAX_EAD_ITEMS && self.items[self.pos].is_none() {
            self.pos += 1;
        }
        if self.pos < MAX_EAD_ITEMS {
            let item = self.items[self.pos].as_ref();
            self.pos += 1;
            item
        } else {
            None
        }
    }
}

#[hax_lib::attributes]
impl<'a> IntoIterator for &'a EadItems {
    type Item = &'a EADItem;

    type IntoIter = EadItemsIter<'a>;

    #[hax_lib::ensures(|_| true)]
    fn into_iter(self) -> Self::IntoIter {
        EadItemsIter {
            items: &self.items,
            pos: 0,
        }
    }
}

#[hax_lib::attributes]
impl EadItems {
    #[hax_lib::ensures(|_| true)]
    pub fn invariant(&self) -> bool {
        for i in 0..MAX_EAD_ITEMS {
            if let Some(item) = &self.items[i] {
                if !item.invariant() {
                    return false;
                }
            }
        }
        true
    }

    #[hax_lib::ensures(|r| r.invariant())]
    pub fn new() -> Self {
        Self {
            items: core::array::from_fn(|_| None),
        }
    }

    #[hax_lib::requires(self.invariant() && item.invariant())]
    #[hax_lib::ensures(|_| future(self).invariant())]
    pub fn try_push(&mut self, item: EADItem) -> Result<(), EADItem> {
        // Not using iter_mut because hax wouldn't like that.
        for i in 0..MAX_EAD_ITEMS {
            if self.items[i].is_none() {
                self.items[i] = Some(item);
                return Ok(());
            }
        }
        Err(item)
    }

    #[hax_lib::ensures(|_| true)]
    pub fn iter(&self) -> EadItemsIter<'_> {
        self.into_iter()
    }

    /// Checks whether there are critical items remaining; if so, it returns the corresponding
    /// error.
    ///
    /// Call this whenever processing EAD items after all processable items have been removed.
    #[hax_lib::ensures(|_| true)]
    pub fn processed_critical_items(&self) -> Result<(), LAKEError> {
        for i in 0..MAX_EAD_ITEMS {
            if self.items[i].as_ref().is_some_and(|i| i.is_critical) {
                return Err(LAKEError::EADUnprocessable);
            }
        }
        Ok(())
    }

    #[hax_lib::requires(self.invariant())]
    #[hax_lib::ensures(|r| future(self).invariant() && match r {
        Some(item) => item.invariant(),
        None => true,
    })]
    pub fn pop_by_label(&mut self, label: u16) -> Option<EADItem> {
        // Not using iter_mut because hax wouldn't like that.
        for i in 0..MAX_EAD_ITEMS {
            if self.items[i].as_ref().is_some_and(|i| i.label == label) {
                return self.items[i].take();
            }
        }
        None
    }

    // This is frequently tested for, but maybe shouldn't wind up in the final API, because outside
    // of tests that's not a meanginful question.
    #[hax_lib::ensures(|_| true)]
    pub fn len(&self) -> usize {
        let mut count = 0;
        for i in 0..MAX_EAD_ITEMS {
            if self.items[i].is_some() {
                count += 1;
            }
        }
        count
    }

    // This is frequently tested for, but maybe shouldn't wind up in the final API, because outside
    // of tests that's not a meanginful question.
    #[hax_lib::ensures(|_| true)]
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// Encodes all items of self into a buffer.
    ///
    /// If this errs, some EADs may already have been encoded.
    #[hax_lib::requires(self.invariant() && output.invariant())]
    #[hax_lib::ensures(|_| future(output).invariant())]
    pub fn encode<const N: usize>(&self, output: &mut LakeBuffer<N>) -> Result<(), LAKEError> {
        for i in 0..MAX_EAD_ITEMS {
            if let Some(ead_item) = &self.items[i] {
                let encoded = ead_item.encode()?;
                output
                    .extend_from_slice(encoded.as_slice())
                    .map_err(|_| LAKEError::EadTooLongError)?;
            }
        }
        Ok(())
    }
}

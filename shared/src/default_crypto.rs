//! Default crypto backends for lakers examples and demos.
//!
//! The backend is picked by a feature (`rustcrypto`, `cryptocell310`, `cryptocell312`, `cracen` or
//! `stm32wba55`). Production applications are encouraged to pick a back-end directly and pass that
//! into their application over selecting a [`default_crypto()`], as defaults are not stable.

cfg_if::cfg_if!(
    if #[cfg(feature = "rustcrypto")] {
        pub type DefaultCrypto = embedded_cal_rustcrypto::RustcryptoCalExtender<
            embedded_cal_rand::WithRng<embedded_cal::empty::EmptyCal, rand_core::UnwrapErr<getrandom::SysRng>>,
        >;
        pub const fn default_crypto() -> DefaultCrypto {
            embedded_cal_rustcrypto::RustcryptoCalExtender::new_extending(embedded_cal_rand::WithRng {
                cal: embedded_cal::empty::EmptyCal,
                rng: rand_core::UnwrapErr(getrandom::SysRng),
            })
        }
    } else if #[cfg(feature = "_cryptocell")] {
        pub struct CryptoCellExtConfig;
        impl embedded_cal_software_demo::ExtenderConfig for CryptoCellExtConfig {
            const IMPLEMENT_SHA2SHORT: bool = true;
            const IMPLEMENT_SHA2SHORT_PLUMBING: bool = false;
            type Base = embedded_cal_cryptocell::CryptoCellCal;
        }
        pub type DefaultCrypto = embedded_cal_software_demo::Extender<CryptoCellExtConfig>;
        /// Only call this once: dropping the returned value turns off the CryptoCell.
        pub fn default_crypto() -> DefaultCrypto {
            embedded_cal_software_demo::Extender::new(embedded_cal_cryptocell::CryptoCellCal::new(
                embedded_cal_cryptocell::Peripherals::all(),
            ))
        }
    } else if #[cfg(feature = "cracen")] {
        pub struct Nrf54l15ExtConfig;
        impl embedded_cal_software_demo::ExtenderConfig for Nrf54l15ExtConfig {
            const IMPLEMENT_SHA2SHORT: bool = true;
            const IMPLEMENT_SHA2SHORT_PLUMBING: bool = false;
            type Base = embedded_cal_nrf54l15::Nrf54l15Cal;
        }
        pub type DefaultCrypto = embedded_cal_software_demo::Extender<Nrf54l15ExtConfig>;
        /// Only call this once: dropping the returned value turns off the CRACEN.
        pub fn default_crypto() -> DefaultCrypto {
            embedded_cal_software_demo::Extender::new(embedded_cal_nrf54l15::Nrf54l15Cal::new(
                nrf_pac::CRACEN_S,
                nrf_pac::CRACENCORE_S,
            ))
        }
    } else if #[cfg(feature = "stm32wba55")] {
        pub struct Stm32wba55ExtConfig;
        impl embedded_cal_software_demo::ExtenderConfig for Stm32wba55ExtConfig {
            const IMPLEMENT_SHA2SHORT: bool = true;
            const IMPLEMENT_SHA2SHORT_PLUMBING: bool = false;
            type Base = embedded_cal_stm32wba55::Stm32wba55Cal;
        }
        pub type DefaultCrypto = embedded_cal_software_demo::Extender<Stm32wba55ExtConfig>;
        /// Only call this once: dropping the returned value turns off the crypto peripherals.
        pub fn default_crypto() -> DefaultCrypto {
            embedded_cal_software_demo::Extender::new(embedded_cal_stm32wba55::Stm32wba55Cal::new(
                stm32_metapac::HASH,
                stm32_metapac::RCC,
                stm32_metapac::RNG,
                stm32_metapac::AES,
                stm32_metapac::PKA,
            ))
        }
    }
);

/// See test_implements_crypto
#[allow(dead_code)]
fn test_helper<T: crate::Crypto>() {}

/// Ensure at build time that whichever type as selected for Crypto actually is usable with lakers,
/// and that one is actually defined.
#[allow(dead_code)]
fn test_implements_crypto() {
    test_helper::<DefaultCrypto>()
}

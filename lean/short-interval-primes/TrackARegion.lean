import VkGrowthPow
import HighZeros
set_option autoImplicit false
namespace ShortPrimes
theorem power_region : PowerRegion := Salt.Vk.zeta_zero_free_region_pow
theorem track_a : TrackATarget := track_a_of_power_region power_region
end ShortPrimes

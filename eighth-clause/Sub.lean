import Theorems.Riemann
import DepCheck
#depreport HeightUpperBound.exists_nearHeightLEOn_windowStack "/tmp/depcheck/upper.txt" "exists_isTeichmullerAction" "IsFrobenius" "inner_red_coneAdd_le_swap" "exists_spectralMeasure"
#depreport FiltrationCone.SplittingHoms.IsFrobenius.inner_red_coneAdd_le_swap "/tmp/depcheck/swap.txt" "exists_isTeichmullerAction" "IsFrobenius" "inner_red_coneAdd_le_swap" "exists_spectralMeasure"
#depreport FiltrationCone.IsPeriodSum.red_digitPoint "/tmp/depcheck/reddigit.txt" "exists_isTeichmullerAction" "IsFrobenius" "inner_red_coneAdd_le_swap" "exists_spectralMeasure"
#depreport FiltrationCone.lipschitzHeight_coneAdd_le "/tmp/depcheck/height.txt" "exists_isTeichmullerAction" "IsFrobenius" "inner_red_coneAdd_le_swap" "exists_spectralMeasure"
#depreport IsDedekindDomain.HeightOneSpectrum.isLocalPairing_pairing "/tmp/depcheck/pairing.txt" "exists_isTeichmullerAction" "IsFrobenius" "inner_red_coneAdd_le_swap" "exists_spectralMeasure"

import HashCons
import HashCons.Macros
import Examples.BDD
open HashCons

derive_realizable BDD spec B

-- Verify generated definitions exist
#check @B
#check @LiftRel
#check @HCRealize

-- Verify instances are registered
example {σ : Type} {dom : σ → BDD._hcInd → Prop} [MapLike σ BDD._hcInd BDD dom] :
    Realizable BDD B (HCState σ) := inferInstance
example {σ : Type} {dom : σ → BDD._hcInd → Prop} [MapLike σ BDD._hcInd BDD dom] :
    LawfulRealizable BDD B σ := inferInstance

-- Verify generated helpers
#check @liftRel_eq
#check @hashcons_N

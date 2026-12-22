import Kernel.Proofs.PrepMapMoves
import Kernel.Proofs.PrepMapBytes

namespace Kernel.Proofs.Direct.PrepMap
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {l : Loader} {w : InitialWorld} {env : PlatformEnv} {m : Ram}
variable {s : Scan} {r : PhysRange}

def failByte (s : Scan) (c si r9 : Addr) (af bf : Bool) : BitVec 8 :=
  let lo := mergeGPR 8 (setccSpec (condHolds 4 (cmpSpec (mark s.low) 0))) c
  let hi := mergeGPR 8 (setccSpec (condHolds 4 (cmpSpec (mark s.high) 0))) si
  let bad := mergeGPR 8 (orSpec af (lo.setWidth 8) (r9.setWidth 8)).1 lo
  let both := mergeGPR 8 (orSpec bf (bad.setWidth 8) (hi.setWidth 8)).1 bad
  both.setWidth 8

theorem Scan.Accept.status (ok : Accept l s) {r9 : Addr} (endMap : r9.setWidth 8 = 0)
    (c si : Addr) (af bf : Bool) : failByte s c si r9 af bf = 0 := by
  simp only [failByte,PrepParams.low_byte,Form.or_value,endMap,ok.low,ok.high]
  rfl

theorem info_mask (x : BitVec 32) (af : Bool) :
    condHolds 5 (testSpec af x 0xfff00000) = decide (0x100000 ≤ x.toNat) := by
  change (!(x &&& 0xfff00000 == 0)) = decide (0x100000#32 ≤ x)
  bv_kernel

theorem Scan.Seen.info_check (seen : Seen l l.entries.length s) (h : l.Valid w env m)
    (af : Bool) :
    condHolds 5 (testSpec af (l.info.setWidth 32) 0xfff00000) = true ∨
    (condHolds 5 (testSpec af (l.info.setWidth 32) 0xfff00000) = false ∧
     condHolds 7 (cmpSpec (l.info + 52) (bump s.conventional)) = false) := by
  have safe := (LoaderSpan.info_ok h).1
  have lo : (l.info.setWidth 32).toNat = l.info.toNat := spanLo_value safe
  have lim : l.info.toNat + 52 ≤ 0x40000000 := LoaderSpan.safe_bound safe
  have top : (l.info + 52).toNat = l.info.toNat + 52 := addr_sum _ 52 (by omega)
  have covered := (seen.accept h).info
  rw [info_mask,lo,PrepParams.cmp_ja,top,bump,addr_nat seen.convBound]
  simp only [decide_eq_true_eq,decide_eq_false_iff_not]
  omega

def FitsConventional (s : Scan) (r : PhysRange) : Prop :=
  condHolds 7 (cmpSpec (spanLo r) 0xfffff) = true ∨
  (condHolds 7 (cmpSpec (spanLo r) 0xfffff) = false ∧
   condHolds 6 (cmpSpec ((spanHi r).setWidth 64) (bump s.conventional)) = true)

theorem fits_conventional (safe : SafeSpan r) (small : s.conventional < 2^64)
    (cov : r.base.toNat ≤ 0xfffff → r.base.toNat + r.size ≤ s.conventional) :
    FitsConventional s r := by
  have bound := LoaderSpan.safe_bound safe
  unfold FitsConventional
  rw [PrepParams.cmp_ja,spanLo_value safe,PrepParams.cmp_jbe,spanHi_wide safe,bump,bump,
    addr_sum _ _ (by omega),addr_nat small]
  simp only [BitVec.reduceToNat,decide_eq_true_eq,decide_eq_false_iff_not]
  omega

theorem Scan.Seen.fits (seen : Seen l l.entries.length s) (h : l.Valid w env m) :
    FitsConventional s ⟨l.map,24*l.entries.length⟩ ∧
    FitsConventional s ⟨l.mods,16*l.sources.length⟩ ∧ FitsConventional s ⟨l.cmd,256⟩ := by
  have ok := seen.accept h
  exact ⟨fits_conventional (LoaderSpan.map_ok h).1 seen.convBound ok.map,
    fits_conventional (LoaderSpan.descriptors_ok h).1 seen.convBound ok.mods,
    fits_conventional h.commandLine.1 seen.convBound ok.cmd⟩

theorem fits_loop (h : FitsConventional s r) :
    condHolds 7 (cmpSpec (spanLo r) 0xfffff) = true ∨
    (condHolds 7 (cmpSpec (spanLo r) 0xfffff) = false ∧
     condHolds 3 (cmpSpec (bump s.conventional) ((spanHi r).setWidth 64)) = true) := by
  unfold FitsConventional at h
  rw [PrepParams.cmp_jbe] at h
  rw [atLeast]
  exact h

end Kernel.Proofs.Direct.PrepMap

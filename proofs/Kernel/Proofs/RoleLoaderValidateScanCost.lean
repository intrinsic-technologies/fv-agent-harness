import Kernel.Proofs.ProcRecoveryScanStagedTable

namespace Kernel.Proofs.Direct.ProcRecovery.Validate
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Guarantees Kernel.Proofs.KernelObjects.ElfLoader
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false

def Staged (L : Nat) (p : Addr) : Prop := Window 0x629580 64 p ∨ Window 0x6295c0 L p

variable {m t : Ram} {L : Nat} {src : Addr}

theorem staged_row (fr : Frame (Staged L) m t) {i : Nat} (hi : 56*i + 56 ≤ L) (hL : L ≤ 896) :
    phType t (phAt i) = phType m (phAt i) ∧ phOff t (phAt i) = phOff m (phAt i) ∧
    phVa t (phAt i) = phVa m (phAt i) ∧ phFilesz t (phAt i) = phFilesz m (phAt i) ∧
    phMemsz t (phAt i) = phMemsz m (phAt i) := by
  have pos : (phAt i).toNat = 0x6295c0 + 56*i := phdr0_toNat_eq (by omega)
  have area : Inside (Staged L) (phAt i) 56 :=
    ⟨by omega,by omega,fun p lo up => .inr ⟨by omega,by omega⟩⟩
  have ty : Inside (Staged L) (phAt i) 4 :=
    ⟨by omega,by omega,fun p lo up => .inr ⟨by omega,by omega⟩⟩
  exact ⟨fr.load (n := 32) ty,fr.load (n := 64) (area.sub 8 8 (by decide)),
    fr.load (n := 64) (area.sub 16 8 (by decide)),fr.load (n := 64) (area.sub 32 8 (by decide)),
    fr.load (n := 64) (area.sub 40 8 (by decide))⟩

theorem staged_head (fr : Frame (Staged L) m t) {a : Addr} {k : Nat}
    (lo : 0x629580 ≤ a.toNat) (hi : a.toNat + k/8 ≤ 0x6295c0) : memLoad t a k = memLoad m a k :=
  fr.load ⟨by omega,by omega,fun p l u => .inl ⟨by omega,by omega⟩⟩

theorem check_eq {ph size : Addr} (off : phOff t ph = phOff m ph) (va : phVa t ph = phVa m ph)
    (fs : phFilesz t ph = phFilesz m ph) (ms : phMemsz t ph = phMemsz m ph) :
    Check.valid t ph size = Check.valid m ph size ∧ Check.cost t ph size = Check.cost m ph size ∧
    Check.endVal t ph = Check.endVal m ph := by
  have big : Check.big t ph = Check.big m ph := by unfold Check.big; rw [fs,ms]
  have empty : Check.empty t ph = Check.empty m ph := by unfold Check.empty; rw [ms]
  have obad : Check.offsetBad t ph size = Check.offsetBad m ph size := by
    unfold Check.offsetBad; rw [off]
  have short : Check.shortFile t ph size = Check.shortFile m ph size := by
    unfold Check.shortFile; rw [fs,off]
  have outs : Check.outside t ph = Check.outside m ph := by unfold Check.outside; rw [va]
  have over : Check.overflow t ph = Check.overflow m ph := by unfold Check.overflow; rw [ms,va]
  have early : Check.early t ph size = Check.early m ph size := by
    unfold Check.early; rw [big,empty,obad,short,outs]
  have sc : Check.scanCost t ph size = Check.scanCost m ph size := by
    unfold Check.scanCost; rw [big,empty,obad,short,outs]
  have tc : Check.tailCost t ph = Check.tailCost m ph := by unfold Check.tailCost; rw [over]
  refine ⟨?_,?_,?_⟩
  · unfold Check.valid; rw [big,empty,obad,short,outs,over]
  · unfold Check.cost; rw [sc,early,tc]
  · unfold Check.endVal; rw [ms,va]

theorem row_eq (fr : Frame (Staged L) m t) (hL : L ≤ 896) (sz : elfSrcSize t src = elfSrcSize m src)
    {k : Nat} (hk : 56*k + 56 ≤ L) :
    Scan.rowCostG src t k = Scan.rowCostG src m k ∧
    (Scan.rowStops src t k ↔ Scan.rowStops src m k) ∧
    Check.endVal t (phAt k) = Check.endVal m (phAt k) ∧ phType t (phAt k) = phType m (phAt k) ∧
    phVa t (phAt k) = phVa m (phAt k) := by
  obtain ⟨ty,off,va,fs,ms⟩ := staged_row fr hk hL
  obtain ⟨v,c,e⟩ := check_eq (size := elfSrcSize m src) off va fs ms
  refine ⟨?_,?_,e,ty,va⟩
  · unfold Scan.rowCostG; rw [ty,sz,v,c]
  · unfold Scan.rowStops; rw [ty,sz,v]

theorem loopG_eq (fr : Frame (Staged L) m t) (hL : L ≤ 896) (sz : elfSrcSize t src = elfSrcSize m src) :
    ∀ k, 56*k ≤ L → Scan.loopG src t k = Scan.loopG src m k
  | 0, _ => rfl
  | k+1, hk => by
    have ih := loopG_eq fr hL sz k (by omega)
    obtain ⟨rc,rs,_⟩ := row_eq fr hL sz (k := k) (by omega)
    rw [Scan.loopG.eq_2,Scan.loopG.eq_2,ih,rc,decide_eq_decide.mpr rs]

theorem accG_eq (fr : Frame (Staged L) m t) (hL : L ≤ 896) (sz : elfSrcSize t src = elfSrcSize m src)
    (entry : Addr) : ∀ k, 56*k ≤ L → Scan.accG t entry k = Scan.accG m entry k
  | 0, _ => rfl
  | k+1, hk => by
    have ih := accG_eq fr hL sz entry k (by omega)
    obtain ⟨_,_,e,ty,va⟩ := row_eq fr hL sz (k := k) (by omega)
    have up : (Scan.accG m entry k).update entry t k = (Scan.accG m entry k).update entry m k := by
      unfold Scan.Acc.update; rw [e,va]
    rw [Scan.accG.eq_2,Scan.accG.eq_2,ih,ty,up]

theorem scanCost_eq (fr : Frame (Staged L) m t) (hL : L = 56 * (Count.value m).toNat)
    (small : (Count.value m).toNat ≤ 16) (sz : elfSrcSize t src = elfSrcSize m src) :
    Scan.scanCostG src t = Scan.scanCostG src m := by
  have L896 : L ≤ 896 := by omega
  have cv : Count.value t = Count.value m := staged_head fr (by decide) (by decide)
  have en : memLoad t 0x629598 64 = memLoad m 0x629598 64 := staged_head fr (by decide) (by decide)
  have lp := loopG_eq fr L896 sz (Count.value m).toNat (by omega)
  have ac := accG_eq fr L896 sz (memLoad m 0x629598 64) (Count.value m).toNat (by omega)
  unfold Scan.scanCostG
  rw [cv,en,lp,ac]

end Kernel.Proofs.Direct.ProcRecovery.Validate

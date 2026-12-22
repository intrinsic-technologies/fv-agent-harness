import Kernel.Spec.Machine.Virtual
import Harness.Proofs.Window.Range

set_option autoImplicit false
set_option maxRecDepth 4096
namespace JobChannel.Startup.Window
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Kernel.Spec.Layout
open JobChannel.Startup.RingThree

open X86.Machine.Bindings.PhysicalAccess

variable [b : Bindings] {s : RamState} {a : Home} {live : Present}

omit b in
theorem offset (a : Home) {v : Nat} (lo : startVA ≤ v) (i : Nat) :
    base a (v+i) = base a v + BitVec.ofNat 64 i := by
  simp only [base,word,BitVec.ofNat_add_ofNat]
  exact congrArg (BitVec.ofNat 64) (show a.data*4096 + (v+i-startVA) =
    a.data*4096 + (v-startVA) + i by omega)

omit b in
theorem at_byte (a : Home) {v n : Nat} (span : Span live v n) (k : Nat) (lt : k < n) :
    (view a live).vaToPa (BitVec.ofNat 64 (v+k)) = some (base a v + BitVec.ofNat 64 k) := by
  rw [←offset a (show startVA ≤ v from (span 0 (by omega)).1)]
  exact address a (span k lt)

theorem data_access (h : Image a live s.external) (cap : (a.data+pages)*4096 ≤ 2^physicalBits)
    (ctl : Controls (view a live) s) (wb : WriteBack a live s)
    (l : Address_Translation) (mode : Memory_Access_Type) (count : Nat)
    (hnum : l.num_bytes = count) (pos : 0 < count) (bound : count ≤ 4096)
    (shadow : l.is_shadow_stack_access = false) (cpl : l.translation_cpl = 3)
    (explicit : l.is_implicit_supervisor_mode_access = false)
    (span : Span live l.linear_address.toNat count) :
    ∃ ph, (Translate_Linear_To_Physical l mode).run s = (.ok ph,s) ∧
      IdentityAccess ph (base a l.linear_address.toNat) count := by
  have m : (view a live).vaToPa l.linear_address = some (base a l.linear_address.toNat) :=
    translates.mpr ⟨span 0 pos,rfl⟩
  by_cases cross : 4096 < (l.linear_address.toNat : Int) % 4096 + l.num_bytes
  · let k := 4096 - l.linear_address.toNat % 4096
    have lt : k < count := by unfold k; omega
    have e2 : (secondPageAccess l).linear_address.toNat = l.linear_address.toNat + k := by
      have := no_wrap span pos
      change (l.linear_address.toNat + (BitVec.ofInt 64
        (pageHeadBytes l.linear_address)).toNat) % 2 ^ 64 = _
      rw [pageHeadBytes_eq, BitVec.ofInt_natCast, BitVec.toNat_ofNat]
      unfold k
      omega
    have m2 : (view a live).vaToPa (secondPageAccess l).linear_address =
        some (base a l.linear_address.toNat + BitVec.ofNat 64 k) := by
      apply translates.mpr
      rw [e2]
      exact ⟨span k lt,offset a (span 0 pos).1 k⟩
    obtain ⟨tr1,h1,pa1,sz1,wb1,_⟩ := resolve h cap ctl (firstPageAccess l) mode m shadow cpl
      explicit (wb _ _ m)
    obtain ⟨tr2,h2,pa2,_⟩ := resolve h cap ctl (secondPageAccess l) mode m2 shadow cpl
      explicit (wb _ _ m2)
    refine ⟨_,translateLinearToPhysical_run_of_split s s s l mode tr1 tr2 ctl.cr0
      (isLinearAccessSplitAcross4KBPages_run_of_crosses s _ _ ctl.cr0 (by omega) cross) h1 h2,
      ⟨by show 0 ≤ l.translation_cpl ∧ l.translation_cpl ≤ 3; omega,fun _ => ?_,fun i => ?_,wb1⟩⟩
    · show 0 < tr1.size_in_bytes ∧ tr1.size_in_bytes < (count : Int)
      rw [sz1]
      show 0 < pageHeadBytes l.linear_address ∧ pageHeadBytes l.linear_address < (count : Int)
      rw [pageHeadBytes_eq]
      omega
    · have sz : tr1.size_in_bytes = (k : Int) := sz1.trans (pageHeadBytes_eq _)
      simp only [physicalByteAddress,splitTranslation,Bool.true_and,sz,Int.toNat_natCast,pa2,pa1]
      split
      · rename_i hge
        have ge : k ≤ i := by simpa using hge
        change base a l.linear_address.toNat + BitVec.ofNat 64 k +
          BitVec.ofNat 64 (i-k) = _
        rw [BitVec.add_assoc,BitVec.ofNat_add_ofNat,Nat.add_sub_cancel' ge]
      · rfl
  · obtain ⟨tr,ht,pa,_,write,_⟩ := resolve h cap ctl l mode m shadow cpl explicit (wb _ _ m)
    refine ⟨_,translateLinearToPhysical_run s s l mode tr ctl.cr0
      (isLinearAccessSplitAcross4KBPages_run_of_fits s _ _ ctl.cr0 (by omega) (by omega)) ht,
      ⟨by show 0 ≤ l.translation_cpl ∧ l.translation_cpl ≤ 3; omega,fun hs => ?_,fun i => ?_,write⟩⟩
    · cases hs
    · simp only [physicalByteAddress,singleTranslation,Bool.false_and,Bool.false_eq_true,
        ↓reduceIte,pa]
      rfl

end JobChannel.Startup.Window

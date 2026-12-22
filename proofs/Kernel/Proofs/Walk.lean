import Kernel.Proofs.WalkGeneral

namespace Kernel.Proofs.Direct.Walk
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 350000

theorem root_pcd (s : BusCpu) (h : s.CR3.toNat % 4096 = 0) :
    X86.CR3.PCD.run s = (.ok (0#1),s) := by
  have lo : s.CR3.extractLsb' 0 12 = 0#12 := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.extractLsb',h]
  change (Except.ok (s.CR3.extractLsb' 4 1),s) = _
  rw [show s.CR3.extractLsb' 4 1 = 0#1 by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    omega]

theorem root_pwt (s : BusCpu) (h : s.CR3.toNat % 4096 = 0) :
    X86.CR3.PWT.run s = (.ok (0#1),s) := by
  have lo : s.CR3.extractLsb' 0 12 = 0#12 := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.extractLsb',h]
  change (Except.ok (s.CR3.extractLsb' 3 1),s) = _
  rw [show s.CR3.extractLsb' 3 1 = 0#1 by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    omega]

theorem no_restart (s : BusCpu) (v : Addr) :
    (X86.Runtime.guardedBool true (fun () => HLAT.Is_Address_Enabled v)).run s =
      (.ok ⟨false,fun _ => rfl⟩,s) := by
  unfold X86.Runtime.guardedBool
  simp only [dite_true]
  rw [specM_bind_run _ _ (hlat_none s v)]
  rfl

theorem read_four [inst : Bindings] {s : BusCpu} (hc : Controls inst s)
    {l : Address_Translation} (hs : Supervisor l) (access : Memory_Access_Type) {p : Addr}
    (path : Path s.external.ram s.CR3 l.linear_address p) :
    (Translate_With_4Level_Paging l access false).run s = (.ok (translated l p),s) := by
  obtain ⟨root,a,b,c,d,ha,ca,hb,cb,hc',cc,hd,cd,rfl,sa,sb,sc,sd⟩ := path
  exact General.four (l := l) hc access ha (.boot ca) hb cb hc' cc hd
    (.cached hc hs access cd) sa sb sc sd (no_restart s l.linear_address)
    (root_pcd s root) (root_pwt s root)

end Kernel.Proofs.Direct.Walk

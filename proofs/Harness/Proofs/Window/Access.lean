import Harness.Proofs.Window.Tables

set_option autoImplicit false
set_option maxRecDepth 4096
namespace JobChannel.Startup.Window
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Kernel.Spec.Layout
open JobChannel.Startup.RingThree

open Kernel.Spec.World

variable {a : Home} {live : Present} {va pa : Address} {ram : Ram}

theorem writable {p : Path} (r : Writable p) (l : Address_Translation) :
    (p.translation l).is_write_allowed = true := by
  obtain ⟨l4,l3,l2,l1⟩ := r
  change Level_5_Or_4_Paging_PML4E_Type.RW p.pml4e = 1 at l4
  change Level_5_Or_4_Paging_PDPTE_PD_Type.RW p.pdpte = 1 at l3
  change Level_5_Or_4_Paging_PDE_Type.RW p.pde = 1 at l2
  change Level_5_Or_4_Paging_PTE_Type.RW p.pte = 1 at l1
  simp [Path.translation,l4,l3,l2,l1]
  rfl

theorem addressable {bits : Nat} (cap : (a.data+pages)*4096 ≤ 2^bits)
    {j : Nat} (h : j < pages) : Addressable (route a j) bits := by
  have := limits
  have := a.before
  have := a.small
  simp only [Addressable,route,word,BitVec.toNat_ofNat]
  omega

theorem Image.mapping (h : Image a live ram) (m : (view a live).vaToPa va = some pa) :
    Mapping (view a live) ram va pa (route a ((va.toNat-startVA)/4096)) := by
  have := limits
  obtain ⟨ok,rfl⟩ := translates.mp m
  have low := ok.1
  have hi := ok.2.1
  refine ⟨.inl (by omega),?_,h.walk ok,(permissions a (by omega)).1,
    reaches a low hi,reserved ok⟩
  have := a.small
  simp only [word,BitVec.toNat_ofNat]
  omega

variable [Bindings] {s : RamState}

theorem Image.backed (h : Image a live ram) (cap : (a.data+pages)*4096 ≤ 2^physicalBits) :
    UserBacked (view a live) ram := by
  intro va pa m
  have := limits
  have hi := (translates.mp m).1.2.1
  have j : (va.toNat-startVA)/4096 < pages := by omega
  exact ⟨_,h.mapping m,(permissions a j).2.1,addressable cap j⟩

omit [Bindings] in
theorem pat_zero {j : Nat} (a : Home) (_lt : j < pages) (l : Address_Translation) :
    ((route a j).translation l).page_pat_pcd_pwt = 0 := by
  let e := word (a.data+j) 0x67
  have := a.small
  have bits : e.extractLsb' 7 1 = 0 ∧ e.extractLsb' 4 1 = 0 ∧ e.extractLsb' 3 1 = 0 := by
    repeat' first | constructor | apply BitVec.eq_of_toNat_eq
    all_goals
      simp [e,word,BitVec.extractLsb',Nat.shiftRight_eq_div_pow]
      omega
  change Runtime.concatBits (leftSize := 2) (rightSize := 1)
    (Runtime.concatBits (leftSize := 1) (rightSize := 1)
      (e.extractLsb' 7 1) (e.extractLsb' 4 1)) (e.extractLsb' 3 1) = _
  rw [bits.1,bits.2.1,bits.2.2]
  rfl

theorem resolve (h : Image a live s.external) (cap : (a.data+pages)*4096 ≤ 2^physicalBits)
    (ctl : Controls (view a live) s)
    (l : Address_Translation) (mode : Memory_Access_Type)
    (m : (view a live).vaToPa l.linear_address = some pa)
    (shadow : l.is_shadow_stack_access = false) (cpl : l.translation_cpl = 3)
    (explicit : l.is_implicit_supervisor_mode_access = false)
    {mt : Memory_Type} (typed : (Get_Memory_Type pa 0).run s = (.ok mt,s)) :
    ∃ t, (Translate l mode).run s = (.ok t,s) ∧ t.physical_address = pa ∧
      t.size_in_bytes = l.num_bytes ∧ t.memory_type = mt ∧
      t.is_user_mode_address = true ∧ t.is_write_allowed = true := by
  let j := (l.linear_address.toNat-startVA)/4096
  let p := route a j
  have := limits
  have hi := (translates.mp m).1.2.1
  have lt : j < pages := by unfold j; omega
  have walk := h.mapping m
  obtain ⟨ok,user,write⟩ := permissions a lt
  have w := writable write l
  have u := user_permission user l
  have tr := translate_user s l p (ctl.root ▸ walk.entries) ok (addressable cap lt)
    ctl.smrr ctl.cr4 ctl.pks ctl.maxPA ctl.decoder.cetSS shadow ctl.lme cpl explicit
    u mode (fun _ => w) mt (by rw [walk.resolves,pat_zero a lt]; exact typed)
  exact ⟨_,tr,walk.resolves,rfl,rfl,u,w⟩

end JobChannel.Startup.Window

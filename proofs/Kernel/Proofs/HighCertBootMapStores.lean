import Kernel.Proofs.HighCertBootMapRule
import Kernel.Proofs.HighCertBootLow
import Kernel.Proofs.RoleLoaderJournalFx

namespace Kernel.Proofs.Direct.HighCertBoot.Mapping
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees UserMap
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open NicExec (GuardCert SafeJournal)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {s : Fin 16} {va sp ret : Addr} {x y : View}

theorem stackStore (h : MapCaller s va sp ret x) (j : Nat) (fit : j+8 ≤ 64)
    {v : Addr} : SafeJournal (Write.store (bottom sp + bump j) v).journal := by
  refine pushLog (h.area.sub j 8 fit) ?_
  have start := h.bottom_nat
  have limit := h.area.1
  have := h.room
  unfold bump
  rw [addr_sum _ _ (by omega)]
  omega

theorem save_map (h : MapCaller s va sp ret x) (a : MapChecked va x y) :
    GuardCert 6 y (MapSaved (bottom sp) x) := by
  let b := bottom sp
  have stack : Inside Workspace b 64 := h.area
  have pc : y.pc = 0x205404 := a.pc.trans (ite_eq_left h.valid)
  have rsp : y.regs[4] = b+56 :=
    (a.regs 4 (by decide) (by decide)).trans (h.rsp.trans (BitVec.sub_add_cancel sp 56).symm)
  apply GuardCert.atPc pc
  refine GuardCert.issue ip205404 rfl ?_ (fun _ => ?_) fun _ => ?_
  all_goals try direct_normalize
  · simp [rsp,BitVec.sub_eq_add_neg,BitVec.add_assoc]
    exact stack.sub 48 8 (by decide)
  · simp [rsp,BitVec.sub_eq_add_neg,BitVec.add_assoc]
    exact stackStore h 48 (by decide)
  journal_direct_step ip205405 with []
  simp [rsp,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  refine GuardCert.issue ip205408 rfl ?_ (fun _ => ?_) fun _ => ?_
  all_goals try direct_regs [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · exact stack.sub 40 8 (by decide)
  · exact stackStore h 40 (by decide)
  refine GuardCert.issue ip20540a rfl ?_ (fun _ => ?_) fun _ => ?_
  all_goals try direct_regs [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · exact stack.sub 32 8 (by decide)
  · exact stackStore h 32 (by decide)
  refine GuardCert.issue ip20540c rfl ?_ (fun _ => ?_) fun _ => ?_
  all_goals try direct_regs [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · exact stack.sub 24 8 (by decide)
  · exact stackStore h 24 (by decide)
  refine GuardCert.issue ip20540e rfl ?_ (fun _ => ?_) fun _ => ?_
  all_goals try direct_normalize
  · simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    exact stack.sub 16 8 (by decide)
  · simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    exact stackStore h 16 (by decide)
  apply GuardCert.done
  refine ⟨rfl,?_,?_,?_⟩
  · simp [BitVec.sub_eq_add_neg,BitVec.add_assoc,b]
  · intro j hj free
    simp at free
    simp (disch := omega)
    exact a.regs _ hj (by simp; omega)
  · simp [saveMap,b,BitVec.sub_eq_add_neg,BitVec.add_assoc,a.mem,
      a.regs 5 (by decide) (by decide),a.regs 3 (by decide) (by decide),
      a.regs 15 (by decide) (by decide),a.regs 14 (by decide) (by decide),
      a.regs 12 (by decide) (by decide)]

theorem pteStore (valid : Small va) (s : Fin 16) {v : Addr} :
    SafeJournal (Write.store (pte s va) v).journal := by
  have hl : ∀ i : Fin 16, 0x1a00000 ≤ (c6iMetalLayout.slotPml4 i).toNat := by decide
  have area := valid.pte_area s
  have lower := area.2.2 (pte s va) (Nat.le_refl _) (by omega)
  unfold SlotInit.pages Window at lower
  have root := hl s
  exact pushLog (valid.pte_write s) (by omega)

theorem countStore (s : Fin 16) {v : Addr} :
    SafeJournal (Write.store (countAddr s) v).journal := by
  apply SafeJournal.store <;> unfold Separate <;> rw [count_nat] <;>
    simp only [BitVec.reduceToNat] <;> omega

theorem install_page (h : MapCaller s va sp ret x) (a : PageZero s va sp x y) :
    GuardCert 3 y (InstalledPage s va sp x y) := by
  apply GuardCert.atPc a.pc
  journal_reg_step ip205485 with [a.phys]
  refine GuardCert.issue ip205489 rfl ?_ (fun _ => ?_) fun _ => ?_
  all_goals try direct_wide
  all_goals try simp (disch := first | decide +kernel | omega) [a.dest]
  · exact h.small.pte_write s
  · exact pteStore h.small s
  refine GuardCert.issue ip20548d rfl ?_ (fun _ => ?_) fun _ => ?_
  all_goals try direct_regs [incMem64,a.proc]
  · exact count_workspace s
  · exact countStore s
  apply GuardCert.done
  refine ⟨rfl,?_,?_,rfl⟩
  · simpa using a.rsp
  · intro j hj free
    have eq := a.regs j hj free
    simp [mapClobbers] at free
    simp (disch := omega) [eq]

theorem lookupStore (h : Lookup s va sp ret x) {v : Addr} :
    SafeJournal (Write.store (sp-8) v).journal :=
  pushLog (s := sp-8#64) h.stack (by have save := h.save; have lo := h.lo; omega)

theorem va_wrapper (h : VaCaller s va sp ret x) : GuardCert 8 x (Wrapped s va sp ret x) := by
  have st := h.stack
  have inp : Inside Inputs (sp-8#64) 8 := st.mono fun _ => .inl
  apply GuardCert.atPc h.pc
  refine GuardCert.issue ip2056b0 rfl ?_ (fun _ => ?_) fun _ => ?_
  all_goals try direct_normalize
  · rw [h.rsp]; exact st
  · rw [h.rsp]; exact lookupStore h.toLookup
  journal_direct_step ip2056b1 with []
  journal_direct_step ip2056b4 with []
  journal_reg_step ip2056b9 with [h.rsp,h.proc,sub64,sub_value]
  journal_reg_step ip2056bc with [h.rsp]
  journal_reg_step ip2056c0 with [imul32Imm32,imul_value,proc_slot32]
  journal_direct_step ip2056c6 with []
  · exact inp
  refine RoleLoader.Journal.jump ip2056c7 0x207b90 (by decide +kernel) (by decide) rfl ?_
  apply GuardCert.done
  refine ⟨⟨h.afterSave ?_ ?_ h.save_frame,rfl,?_⟩,?_,h.save_frame⟩
  · simpa using h.arg
  · simp [BitVec.sub_add_cancel]
  · simp [bump]
  · intro j hj free
    simp at free
    by_cases rbp : j = 5
    · subst j; simp [word64_at]
    by_cases rsp : j = 4
    · subst j; simp [h.rsp,BitVec.sub_add_cancel]
    simp (disch := omega)

local macro "boot_lookup_start " "[" args:term,* "]" : tactic => `(tactic|
  (journal_direct_step ip207b91 with []
   journal_reg_step ip207b94 with [$args,*]
   journal_read_step ip207b96 with [$args,*]
   · direct_guard [$args,*]
   journal_read_step ip207b9e with [$args,*]
   · direct_guard [$args,*]
   journal_direct_step ip207ba6 with []
   journal_reg_step ip207ba9 with [$args,*]
   journal_direct_step ip207bad with []
   journal_direct_jcc ip207bb1 to 0x207c2e else 0x207bb3))

theorem lookup_select (h : TranslateCaller s va sp ret x) :
    GuardCert 9 x (Selected s va sp x) := by
  have low : (x.regs[7].setWidth 32).setWidth 64 = bump s.val := by
    rw [h.index,UserImage.slot_cast]
  have stack := h.stack
  have baseIn := field_inputs (a := 0x20d020#64) s (by decide) (by decide)
  have sizeIn := UserImage.size_input s
  have data := h.layout.frame (h.save_frame.mono h.data)
  have base : memLoad (memStore x.ram (sp-8#64) x.regs[5])
      (0x20d020#64 + BitVec.ofNat 64 (8*s.val)) 64 = c6iMetalLayout.slotBase s :=
    (data.base s).read
  have size : memLoad (memStore x.ram (sp-8#64) x.regs[5])
      (0x20d0a0#64 + BitVec.ofNat 64 (8*s.val)) 64 = bump (c6iMetalLayout.slotSize s) :=
    (data.size s).read
  apply GuardCert.atPc h.pc
  refine GuardCert.issue ip207b90 rfl ?_ (fun _ => ?_) fun _ => ?_
  all_goals try direct_normalize
  · rw [h.rsp]; exact stack
  · rw [h.rsp]; exact lookupStore h.toLookup
  boot_lookup_start [h.rsp,h.arg,low,base_address,UserImage.size_address,base,size]
  apply GuardCert.done
  refine ⟨⟨⟨?_,?_,rfl⟩,?_,?_,?_⟩,?_,?_⟩
  · simp
  · intro j hj free
    simp at free
    simp (disch := omega)
  · simp
  · simp
  · simpa using h.arg
  · exact small_branch va
  · simp

end Kernel.Proofs.Direct.HighCertBoot.Mapping

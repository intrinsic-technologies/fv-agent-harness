import Kernel.Proofs.DwordCompareSlot
import Kernel.Proofs.FsRecoverySlotInodeForms
import Kernel.Proofs.FsRecoveryInodeBlocks
import Kernel.Proofs.UserCopyRunSlotBulk
import Kernel.Proofs.ProcessRunOrphans

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.ProcessRun (fieldAddr entryAddr field_nat field_workspace)
open Kernel.Proofs.Direct.SlotModel.ProcessRun.Orphan (state pid parent detach free visit
  visitCost cursor scan finish)
open Kernel.Proofs.KernelObjects.Proc (exitOff exitOff_succ)
open Kernel.Proofs.KernelObjects.Ramfs (zext32_low)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

namespace OrphanScan

theorem ip200ff7 : Site 0x200ff7 (Form.signed32 0x48 0xc0 0xffffc700) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip200ffe : Site 0x200ffe (Form.jmp8 0x08) :=
  ⟨Form.jmp8_ok _,Form.jmp8_local _,by decide +kernel,by intro s t; rfl⟩

theorem ip201000 : Site 0x201000 (Direct.UserCopy.Leaf.addRax 0x48 0x390) :=
  ⟨SlotModel.UserCopy.Leaf.addRax_ok _ _ (by unfold RexWPrefix; decide),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip201006 : Site 0x201006 (Form.jcc 4 0x3e) :=
  ⟨Form.jcc_ok _ _,Form.jcc_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip201008 : Site 0x201008 (Form.load32 1 (.base 0 (.d32 0x210dc0))) :=
  ⟨Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,Form.load32_local _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip20100e : Site 0x20100e (Direct.PrepMap.test32 0xc9) :=
  ⟨SlotModel.PrepMap.test32_ok _ rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip201010 : Site 0x201010 (Form.jcc 4 0xee) :=
  ⟨Form.jcc_ok _ _,Form.jcc_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip201012 : Site 0x201012 (Form.load32 2 (.base 0 (.d32 0x210dc8))) :=
  ⟨Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,Form.load32_local _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip20101e : Site 0x20101e (Form.jcc 5 0xe0) :=
  ⟨Form.jcc_ok _ _,Form.jcc_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip201020 : Site 0x201020 (FsRecovery.Fork.storeImm32 (.base 0 (.d32 0x210dc8)) 0) :=
  ⟨SlotModel.FsRecovery.Fork.storeImm32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    SlotModel.FsRecovery.Fork.storeImm32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20102a : Site 0x20102a (Form.cmp32 0xf9 3) :=
  ⟨Form.cmp32_ok _ _ rfl rfl,Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip20102d : Site 0x20102d (Form.jcc 5 0xd1) :=
  ⟨Form.jcc_ok _ _,Form.jcc_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20102f : Site 0x20102f (Form.storeImm 0x48 (.base 0 (.d32 0x210dc0)) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide)
    rfl rfl,Form.storeImm_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20103a : Site 0x20103a (FsRecovery.Fork.storeImm32 (.base 0 (.d32 0x210dc8)) 0) :=
  ⟨SlotModel.FsRecovery.Fork.storeImm32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    SlotModel.FsRecovery.Fork.storeImm32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip201044 : Site 0x201044 (Form.jmp8 0xba) :=
  ⟨Form.jmp8_ok _,Form.jmp8_local _,by decide +kernel,by intro s t; rfl⟩

theorem ip201046 : Site 0x201046 (Form.store32X 0x44 6 (.base 3 (.d32 0x2d0))) :=
  ⟨Form.store32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide)
    rfl rfl,Form.store32X_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20104d : Site 0x20104d (Direct.ProcessRun.cmpDword (.base 3 (.d32 0x2b8)) 0) :=
  ⟨SlotModel.ProcessRun.cmpDword_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Direct.ProcessRun.cmpDword_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip201054 : Site 0x201054 (Form.jcc 4 0x0c) :=
  ⟨Form.jcc_ok _ _,Form.jcc_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip201056 : Site 0x201056 (FsRecovery.Fork.storeImm32 (.base 3 (.d32 0x2b0)) 3) :=
  ⟨SlotModel.FsRecovery.Fork.storeImm32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    SlotModel.FsRecovery.Fork.storeImm32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip201060 : Site 0x201060 (Form.jmp8 0x15) :=
  ⟨Form.jmp8_ok _,Form.jmp8_local _,by decide +kernel,by intro s t; rfl⟩

theorem ip201062 : Site 0x201062 (Form.storeImm 0x48 (.base 3 (.d32 0x2b0)) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide)
    rfl rfl,Form.storeImm_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20106d : Site 0x20106d (FsRecovery.Fork.storeImm32 (.base 3 (.d32 0x2b8)) 0) :=
  ⟨SlotModel.FsRecovery.Fork.storeImm32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    SlotModel.FsRecovery.Fork.storeImm32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem state_ea : ∀ t : Fin 16, exitOff t.val + 0x210dc0#64 = fieldAddr t 688 := by
  decide +kernel

theorem parent_ea : ∀ t : Fin 16, exitOff t.val + 0x210dc8#64 = fieldAddr t 696 := by
  decide +kernel

theorem start_rax : (0xffffc700#32).signExtend 64 = exitOff 0 := by decide

theorem stride : (0x390#32).signExtend 64 = 912#64 := by decide

theorem zero8 : (0#8).signExtend 32 = 0#32 := by decide

theorem zero32 : (0#32).signExtend 64 = 0#64 := by decide

theorem zero32' : (0#32).signExtend 32 = 0#32 := by decide

theorem three32 : (3#32).signExtend 32 = 3#32 := by decide

theorem read (t : Fin 16) {off n : Nat} (h : off + n ≤ 912) :
    Inside Inputs (fieldAddr t off) n :=
  ProcessRun.proc_input t h

theorem slotWrite (t : Fin 16) {off n : Nat} (h : off + n ≤ 912) :
    Inside Workspace (fieldAddr t off) n :=
  ProcessRun.proc_write t h

theorem directWrite (t : Fin 16) {off n : Nat} (h : off + n ≤ 912) :
    Inside Direct.Workspace (fieldAddr t off) n :=
  field_workspace t h

theorem jne_branch {n : Nat} (a b : BitVec n) (yes no : Addr) :
    (if condHolds 5 (cmpSpec a b) then no else yes) = if a = b then yes else no := by
  rw [neq_branch]
  by_cases h : a = b <;> simp [h]

theorem je_branch {n : Nat} (a b : BitVec n) (yes no : Addr) :
    (if condHolds 4 (cmpSpec a b) then yes else no) = if a = b then yes else no := by
  first
    | simp only [condHolds_4,cmpSpec_ZF,beq_iff_eq]
    | (simp only [condHolds_4,cmpSpec_ZF,beq_iff_eq]; rfl)
    | simp [condHolds_4,cmpSpec_ZF]

variable {x : View} {i t : Fin 16} {code : BitVec 32} {m : Ram}

theorem visit_test (pc : x.pc = 0x201008) (ax : x.regs[0] = exitOff t.val) :
    Cert 3 x (fun y => y.pc = (if state x.ram t = 0 then 0x201000 else 0x201012) ∧
      y.regs[1] = (state x.ram t).setWidth 64 ∧ KeepsRegs [1] x.regs y.regs ∧ y.ram = x.ram) := by
  apply Cert.atPc pc
  slot_step ip201008 with [ax,state_ea]
  · exact read t (by decide)
  slot_step ip20100e with [Direct.PrepMap.test32,zext32_low]
  refine Cert.jcc ip201010 0x201000 0x201012 (by decide +kernel) (by decide) (by decide) rfl ?_
  all_goals try direct_normalize
  apply Cert.done
  refine ⟨?_,?_,?_,rfl⟩
  · first
      | exact Direct.FsRecovery.Inode.branch32 _ _ _ _
      | (simp only [StatusFlags.ofRFLAGS_store]; exact Direct.FsRecovery.Inode.branch32 _ _ _ _)
  · simp [state]
  · intro k hk free
    simp at free
    simp (disch := omega)

theorem visit_parent (pc : x.pc = 0x201012) (ax : x.regs[0] = exitOff t.val)
    (bx : x.regs[3] = entryAddr i) :
    Cert 3 x (fun y =>
      y.pc = (if parent x.ram t = pid x.ram i then 0x201020 else 0x201000) ∧
      KeepsRegs [2] x.regs y.regs ∧ y.ram = x.ram) := by
  apply Cert.atPc pc
  slot_step ip201012 with [ax,parent_ea]
  · exact read t (by decide)
  slot_step DwordCompare.ip201018 with [Direct.DwordCompare.regMem,Direct.DwordCompare.loadFlags,
    bx,zext32_low]
  · exact read i (by decide)
  refine Cert.jcc ip20101e 0x201000 0x201020 (by decide +kernel) (by decide) (by decide) rfl ?_
  all_goals try direct_normalize
  apply Cert.done
  refine ⟨?_,?_,rfl⟩
  · try simp only []
    first
      | exact jne_branch _ _ _ _
      | (rw [jne_branch]; rfl)
  · intro k hk free
    simp at free
    simp (disch := omega)

theorem visit_zombie (pc : x.pc = 0x201020) (ax : x.regs[0] = exitOff t.val)
    (cx : x.regs[1] = (state m t).setWidth 64) :
    Cert 3 x (fun y => y.pc = (if state m t = 3 then 0x20102f else 0x201000) ∧
      y.regs = x.regs ∧ y.ram = detach x.ram t) := by
  apply Cert.atPc pc
  slot_step ip201020 with [FsRecovery.Fork.storeImm32,ax,parent_ea]
  · first | exact directWrite t (by decide) | exact slotWrite t (by decide)
  slot_step ip20102a with [cx,zext32_low]
  refine Cert.jcc ip20102d 0x201000 0x20102f (by decide +kernel) (by decide) (by decide) rfl ?_
  all_goals try direct_normalize
  apply Cert.done
  refine ⟨?_,rfl,?_⟩
  · try simp only []
    first
      | exact jne_branch _ _ _ _
      | (rw [jne_branch]; rfl)
  · first | rfl | simp [detach,zero32']

theorem visit_free (pc : x.pc = 0x20102f) (ax : x.regs[0] = exitOff t.val) :
    Cert 3 x (fun y => y.pc = 0x201000 ∧ y.regs = x.regs ∧ y.ram = free x.ram t) := by
  apply Cert.atPc pc
  slot_step ip20102f with [ax,state_ea,zero32]
  · first | exact slotWrite t (by decide) | exact directWrite t (by decide)
  slot_step ip20103a with [FsRecovery.Fork.storeImm32,ax,parent_ea,zero32']
  · first | exact directWrite t (by decide) | exact slotWrite t (by decide)
  refine Cert.jump ip201044 0x201000 (by decide +kernel) (by decide) rfl ?_
  apply Cert.done
  refine ⟨rfl,rfl,?_⟩
  first | rfl | simp [free,detach,zero32,zero32']

theorem visit_next (pc : x.pc = 0x201000) (ax : x.regs[0] = exitOff t.val) :
    Cert 2 x (fun y => y.pc = (if t.val = 15 then 0x201046 else 0x201008) ∧
      y.regs[0] = exitOff (t.val+1) ∧ KeepsRegs [0] x.regs y.regs ∧ y.ram = x.ram) := by
  have stop := ProcRecovery.scan_stop t
  apply Cert.atPc pc
  slot_step ip201000 with [Direct.UserCopy.Leaf.addRax,ax,stride]
  refine Cert.jcc ip201006 0x201046 0x201008 (by decide +kernel) (by decide) (by decide) rfl ?_
  all_goals try direct_normalize
  apply Cert.done
  refine ⟨?_,?_,?_,rfl⟩
  · try simp only []
    change (if (addSpec (exitOff t.val) 912).2.ZF then (0x201046 : Addr) else 0x201008) = _
    rw [stop]
    by_cases last : t.val = 15 <;> simp [last]
  · first
      | exact exitOff_succ t.val
      | (simp only []; exact exitOff_succ t.val)
      | (simp; exact exitOff_succ t.val)
  · intro k hk free
    simp at free
    simp (disch := omega)

theorem visit_run (pc : x.pc = 0x201008) (ax : x.regs[0] = exitOff t.val)
    (bx : x.regs[3] = entryAddr i) :
    Cert (visitCost x.ram i t) x (fun y =>
      y.pc = (if t.val = 15 then 0x201046 else 0x201008) ∧
      y.regs[0] = exitOff (t.val+1) ∧ KeepsRegs [0,1,2] x.regs y.regs ∧
      y.ram = visit x.ram i t) := by
  have wide : ∀ {l : List Nat} {r s : Regs}, KeepsRegs l r s → (∀ a ∈ l, a ∈ [0,1,2]) →
      KeepsRegs [0,1,2] r s := fun h sub => h.mono sub
  have tail : ∀ {y : View}, y.pc = 0x201000 → y.regs[0] = exitOff t.val →
      KeepsRegs [0,1,2] x.regs y.regs →
      Cert 2 y (fun z => z.pc = (if t.val = 15 then 0x201046 else 0x201008) ∧
        z.regs[0] = exitOff (t.val+1) ∧ KeepsRegs [0,1,2] x.regs z.regs ∧ z.ram = y.ram) := by
    intro y yp ya keep
    apply (visit_next yp ya).weaken
    rintro z ⟨zp,za,zk,zr⟩
    exact ⟨zp,za,keep.trans (wide zk (by simp)),zr⟩
  have front : ∀ {n : Nat} {R : View → Prop},
      (∀ y, y.pc = (if state x.ram t = 0 then 0x201000 else 0x201012) →
        y.regs[0] = exitOff t.val → y.regs[3] = entryAddr i →
        y.regs[1] = (state x.ram t).setWidth 64 → KeepsRegs [0,1,2] x.regs y.regs →
        y.ram = x.ram → Cert n y R) → Cert (3 + n) x R := by
    intro n R next
    apply (visit_test pc ax).bind
    rintro y ⟨yp,cy,yk,yr⟩
    exact next y yp ((yk 0 (by decide) (by simp)).trans ax)
      ((yk 3 (by decide) (by simp)).trans bx) cy (wide yk (by simp)) yr
  have middle : ∀ {n : Nat} {R : View → Prop} {y : View}, y.pc = 0x201012 →
      y.regs[0] = exitOff t.val → y.regs[3] = entryAddr i →
      y.regs[1] = (state x.ram t).setWidth 64 → KeepsRegs [0,1,2] x.regs y.regs →
      y.ram = x.ram →
      (∀ z, z.pc = (if parent x.ram t = pid x.ram i then 0x201020 else 0x201000) →
        z.regs[0] = exitOff t.val → z.regs[1] = (state x.ram t).setWidth 64 →
        KeepsRegs [0,1,2] x.regs z.regs → z.ram = x.ram → Cert n z R) → Cert (3 + n) y R := by
    intro n R y yp ya yb cy k1 yr next
    apply (visit_parent yp ya yb).bind
    rintro z ⟨zp,zk,zr⟩
    rw [yr] at zp
    exact next z zp ((zk 0 (by decide) (by simp)).trans ya) ((zk 1 (by decide) (by simp)).trans cy)
      (k1.trans (wide zk (by simp))) (zr.trans yr)
  unfold visitCost visit
  by_cases s0 : state x.ram t = 0
  · simp only [ite_eq_left s0]
    show Cert (3 + 2) x _
    apply front
    intro y yp ya _ _ k1 yr
    rw [ite_eq_left s0] at yp
    apply (tail yp ya k1).weaken
    rintro z ⟨zp,za,zk,zr⟩
    exact ⟨zp,za,zk,zr.trans yr⟩
  simp only [ite_eq_right s0]
  by_cases own : parent x.ram t = pid x.ram i
  · simp only [ite_eq_left own]
    by_cases zombie : state x.ram t = 3
    · simp only [ite_eq_left zombie]
      show Cert (3 + (3 + (3 + (3 + 2)))) x _
      apply front
      intro y yp ya yb cy k1 yr
      rw [ite_eq_right s0] at yp
      apply middle yp ya yb cy k1 yr
      intro z zp za zc k2 zr
      rw [ite_eq_left own] at zp
      apply (visit_zombie (m := x.ram) zp za zc).bind
      rintro u ⟨up,ur,um⟩
      rw [ite_eq_left zombie] at up
      have ua : u.regs[0] = exitOff t.val := by rw [ur]; exact za
      apply (visit_free up ua).bind
      rintro f ⟨fp,fr,fm⟩
      have fa : f.regs[0] = exitOff t.val := by rw [fr,ur]; exact za
      have k4 : KeepsRegs [0,1,2] x.regs f.regs := by rw [fr,ur]; exact k2
      apply (tail fp fa k4).weaken
      rintro g ⟨gp,ga,gk,gr⟩
      exact ⟨gp,ga,gk,by rw [gr,fm,um,zr]⟩
    · simp only [ite_eq_right zombie]
      show Cert (3 + (3 + (3 + 2))) x _
      apply front
      intro y yp ya yb cy k1 yr
      rw [ite_eq_right s0] at yp
      apply middle yp ya yb cy k1 yr
      intro z zp za zc k2 zr
      rw [ite_eq_left own] at zp
      apply (visit_zombie (m := x.ram) zp za zc).bind
      rintro u ⟨up,ur,um⟩
      rw [ite_eq_right zombie] at up
      have ua : u.regs[0] = exitOff t.val := by rw [ur]; exact za
      have k3 : KeepsRegs [0,1,2] x.regs u.regs := by rw [ur]; exact k2
      apply (tail up ua k3).weaken
      rintro g ⟨gp,ga,gk,gr⟩
      exact ⟨gp,ga,gk,by rw [gr,um,zr]⟩
  · simp only [ite_eq_right own]
    show Cert (3 + (3 + 2)) x _
    apply front
    intro y yp ya yb cy k1 yr
    rw [ite_eq_right s0] at yp
    apply middle yp ya yb cy k1 yr
    intro z zp za _ k2 zr
    rw [ite_eq_right own] at zp
    apply (tail zp za k2).weaken
    rintro g ⟨gp,ga,gk,gr⟩
    exact ⟨gp,ga,gk,gr.trans zr⟩

theorem cursor_next (left : Nat) (h : left + 1 < 16) :
    (cursor (left+1)).val + 1 = (cursor left).val := by
  show 16 - (left + 1 + 1) + 1 = 16 - (left + 1)
  omega

theorem scan_run (left : Nat) (hl : left < 16) (pc : x.pc = 0x201008)
    (ax : x.regs[0] = exitOff (cursor left).val) (bx : x.regs[3] = entryAddr i) :
    Cert (ProcessRun.Orphan.scanCost i (left+1) x.ram) x (fun y =>
      y.pc = 0x201046 ∧ KeepsRegs [0,1,2] x.regs y.regs ∧ y.ram = scan i (left+1) x.ram) := by
  induction left generalizing x with
  | zero =>
    rw [ProcessRun.Orphan.scanCost,ProcessRun.Orphan.scanCost,Nat.add_zero]
    apply (visit_run pc ax bx).weaken
    rintro y ⟨yp,_,yk,yr⟩
    refine ⟨?_,yk,?_⟩
    · rw [yp]
      rfl
    · rw [yr]
      rfl
  | succ left ih =>
    rw [ProcessRun.Orphan.scanCost]
    apply (visit_run pc ax bx).bind
    rintro y ⟨yp,ya,yk,yr⟩
    have more : (cursor (left+1)).val ≠ 15 := by
      show 16 - (left + 1 + 1) ≠ 15
      omega
    rw [ite_eq_right more] at yp
    have ya' : y.regs[0] = exitOff (cursor left).val := by rw [ya,cursor_next left hl]
    have yb : y.regs[3] = entryAddr i := (yk 3 (by decide) (by simp)).trans bx
    have rest := ih (x := y) (by omega) yp ya' yb
    rw [yr] at rest
    apply rest.weaken
    rintro z ⟨zp,zk,zr⟩
    refine ⟨zp,yk.trans zk,?_⟩
    rw [zr]
    rfl

theorem finish_test (pc : x.pc = 0x201046) (bx : x.regs[3] = entryAddr i)
    (st : x.regs[14] = code.setWidth 64) :
    Cert 3 x (fun y =>
      y.pc = (if parent (memStore x.ram (fieldAddr i 720) code) i = 0 then 0x201062 else 0x201056) ∧
      y.regs = x.regs ∧ y.ram = memStore x.ram (fieldAddr i 720) code) := by
  apply Cert.atPc pc
  slot_step ip201046 with [Form.store32X,bx,st,zext32_low]
  · first | exact slotWrite i (by decide) | exact directWrite i (by decide)
  slot_step ip20104d with [Direct.ProcessRun.cmpDword,bx,zero8]
  · exact read i (by decide)
  refine Cert.jcc ip201054 0x201062 0x201056 (by decide +kernel) (by decide) (by decide) rfl ?_
  all_goals try direct_normalize
  apply Cert.done
  refine ⟨?_,rfl,rfl⟩
  try simp only []
  first
    | exact je_branch _ _ _ _
    | (rw [je_branch]; rfl)

theorem finish_zombie (pc : x.pc = 0x201056) (bx : x.regs[3] = entryAddr i) :
    Cert 2 x (fun y => y.pc = 0x201077 ∧ y.regs = x.regs ∧
      y.ram = memStore x.ram (fieldAddr i 688) 3#32) := by
  apply Cert.atPc pc
  slot_step ip201056 with [FsRecovery.Fork.storeImm32,bx,three32]
  · first | exact directWrite i (by decide) | exact slotWrite i (by decide)
  refine Cert.jump ip201060 0x201077 (by decide +kernel) (by decide) rfl ?_
  exact .done ⟨rfl,rfl,rfl⟩

theorem finish_free (pc : x.pc = 0x201062) (bx : x.regs[3] = entryAddr i) :
    Cert 2 x (fun y => y.pc = 0x201077 ∧ y.regs = x.regs ∧ y.ram = free x.ram i) := by
  apply Cert.atPc pc
  slot_step ip201062 with [bx,zero32]
  · first | exact slotWrite i (by decide) | exact directWrite i (by decide)
  slot_step ip20106d with [FsRecovery.Fork.storeImm32,bx,zero32']
  · first | exact directWrite i (by decide) | exact slotWrite i (by decide)
  apply Cert.done
  refine ⟨rfl,rfl,?_⟩
  first | rfl | simp [free,detach,zero32,zero32']

theorem finish_run (pc : x.pc = 0x201046) (bx : x.regs[3] = entryAddr i)
    (st : x.regs[14] = code.setWidth 64) :
    Cert 5 x (fun y => y.pc = 0x201077 ∧ y.regs = x.regs ∧ y.ram = finish x.ram i code) := by
  apply (finish_test pc bx st).bind (m := 2)
  rintro y ⟨yp,yr,ym⟩
  have yb : y.regs[3] = entryAddr i := by rw [yr]; exact bx
  by_cases root : parent (memStore x.ram (fieldAddr i 720) code) i = 0
  · rw [ite_eq_left root] at yp
    apply (finish_free yp yb).weaken
    rintro z ⟨zp,zr,zm⟩
    refine ⟨zp,zr.trans yr,?_⟩
    rw [zm,ym]
    simp only [finish]
    rw [ite_eq_left root]
  · rw [ite_eq_right root] at yp
    apply (finish_zombie yp yb).weaken
    rintro z ⟨zp,zr,zm⟩
    refine ⟨zp,zr.trans yr,?_⟩
    rw [zm,ym]
    simp only [finish]
    rw [ite_eq_right root]

theorem entry_run (pc : x.pc = 0x200ff7) :
    Cert 2 x (fun y => y.pc = 0x201008 ∧ y.regs[0] = exitOff 0 ∧
      KeepsRegs [0] x.regs y.regs ∧ y.ram = x.ram) := by
  apply Cert.atPc pc
  slot_step ip200ff7 with [start_rax]
  refine Cert.jump ip200ffe 0x201008 (by decide +kernel) (by decide) rfl ?_
  apply Cert.done
  refine ⟨rfl,?_,?_,rfl⟩
  · first | rfl | simp
  · intro k hk free
    simp at free
    simp (disch := omega)

theorem orphanScan (pc : x.pc = 0x200ff7) (bx : x.regs[3] = entryAddr i)
    (st : x.regs[14] = code.setWidth 64) :
    Cert (2 + (ProcessRun.Orphan.scanCost i 16 x.ram + 5)) x (fun y =>
      y.pc = 0x201077 ∧ KeepsRegs [0,1,2] x.regs y.regs ∧
      y.ram = ProcessRun.Orphan.result x.ram i code) := by
  apply (entry_run pc).bind
  rintro y ⟨yp,ya,yk,yr⟩
  have yb : y.regs[3] = entryAddr i := (yk 3 (by decide) (by simp)).trans bx
  have ys : y.regs[14] = code.setWidth 64 := (yk 14 (by decide) (by simp)).trans st
  have go := scan_run (i := i) 15 (by decide) yp (by rw [ya]; rfl) yb
  rw [yr] at go
  apply go.bind
  rintro z ⟨zp,zk,zr⟩
  have zb : z.regs[3] = entryAddr i := (zk 3 (by decide) (by simp)).trans yb
  have zs : z.regs[14] = code.setWidth 64 := (zk 14 (by decide) (by simp)).trans ys
  apply (finish_run zp zb zs).weaken
  rintro u ⟨up,ur,um⟩
  refine ⟨up,?_,?_⟩
  · rw [ur]
    exact (yk.mono (by simp)).trans zk
  · rw [um,zr]
    rfl

end OrphanScan

end Kernel.Proofs.Direct.SlotModel.FaultDispatch

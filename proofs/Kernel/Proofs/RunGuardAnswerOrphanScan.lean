import Kernel.Proofs.RunGuardAnswerOrphanLog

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

namespace OrphanScan.Log

variable {x : View} {i t : Fin 16} {code : BitVec 32} {m : Ram}

theorem visit_test (pc : x.pc = 0x201008) (ax : x.regs[0] = exitOff t.val) :
    Code 3 x (fun y => y.pc = (if state x.ram t = 0 then 0x201000 else 0x201012) ∧
      y.regs[1] = (state x.ram t).setWidth 64 ∧ KeepsRegs [1] x.regs y.regs ∧ y.ram = x.ram) := by
  apply Code.atPc pc
  orphan_log_step ip201008 with [ax,state_ea]
  · exact read t (by decide)
  orphan_log_step ip20100e with [Direct.PrepMap.test32,zext32_low]
  refine Code.jcc (Registry.PC.Mx.mark _ _ ip201010 rfl Registry.PC.Mx.unchanged) 0x201000 0x201012 (by decide +kernel) (by decide) (by decide) rfl ?_
  all_goals try direct_normalize
  apply Code.done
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
    Code 3 x (fun y =>
      y.pc = (if parent x.ram t = pid x.ram i then 0x201020 else 0x201000) ∧
      KeepsRegs [2] x.regs y.regs ∧ y.ram = x.ram) := by
  apply Code.atPc pc
  orphan_log_step ip201012 with [ax,parent_ea]
  · exact read t (by decide)
  orphan_log_step DwordCompare.ip201018 with [Direct.DwordCompare.regMem,Direct.DwordCompare.loadFlags,
    bx,zext32_low]
  · exact read i (by decide)
  refine Code.jcc (Registry.PC.Mx.mark _ _ ip20101e rfl Registry.PC.Mx.unchanged) 0x201000 0x201020 (by decide +kernel) (by decide) (by decide) rfl ?_
  all_goals try direct_normalize
  apply Code.done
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
    Code 3 x (fun y => y.pc = (if state m t = 3 then 0x20102f else 0x201000) ∧
      y.regs = x.regs ∧ y.ram = detach x.ram t) := by
  apply Code.atPc pc
  orphan_log_step ip201020 with [FsRecovery.Fork.storeImm32,ax,parent_ea]
  · first | exact directWrite t (by decide) | exact slotWrite t (by decide)
  · exact Allowed.detach t
  orphan_log_step ip20102a with [cx,zext32_low]
  refine Code.jcc (Registry.PC.Mx.mark _ _ ip20102d rfl Registry.PC.Mx.unchanged) 0x201000 0x20102f (by decide +kernel) (by decide) (by decide) rfl ?_
  all_goals try direct_normalize
  apply Code.done
  refine ⟨?_,rfl,?_⟩
  · try simp only []
    first
      | exact jne_branch _ _ _ _
      | (rw [jne_branch]; rfl)
  · first | rfl | simp [detach,zero32']

theorem visit_free (pc : x.pc = 0x20102f) (ax : x.regs[0] = exitOff t.val) :
    Code 3 x (fun y => y.pc = 0x201000 ∧ y.regs = x.regs ∧ y.ram = free x.ram t) := by
  apply Code.atPc pc
  orphan_log_step ip20102f with [ax,state_ea,zero32]
  · first | exact slotWrite t (by decide) | exact directWrite t (by decide)
  · exact Allowed.release t
  orphan_log_step ip20103a with [FsRecovery.Fork.storeImm32,ax,parent_ea,zero32']
  · first | exact directWrite t (by decide) | exact slotWrite t (by decide)
  · exact Allowed.detach t
  refine Code.jump (Registry.PC.Mx.mark _ _ ip201044 rfl Registry.PC.Mx.unchanged) 0x201000 (by decide +kernel) (by decide) rfl ?_
  apply Code.done
  refine ⟨rfl,rfl,?_⟩
  first | rfl | simp [free,detach,zero32,zero32']

theorem visit_next (pc : x.pc = 0x201000) (ax : x.regs[0] = exitOff t.val) :
    Code 2 x (fun y => y.pc = (if t.val = 15 then 0x201046 else 0x201008) ∧
      y.regs[0] = exitOff (t.val+1) ∧ KeepsRegs [0] x.regs y.regs ∧ y.ram = x.ram) := by
  have stop := ProcRecovery.scan_stop t
  apply Code.atPc pc
  orphan_log_step ip201000 with [Direct.UserCopy.Leaf.addRax,ax,stride]
  refine Code.jcc (Registry.PC.Mx.mark _ _ ip201006 rfl Registry.PC.Mx.unchanged) 0x201046 0x201008 (by decide +kernel) (by decide) (by decide) rfl ?_
  all_goals try direct_normalize
  apply Code.done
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
    Code (visitCost x.ram i t) x (fun y =>
      y.pc = (if t.val = 15 then 0x201046 else 0x201008) ∧
      y.regs[0] = exitOff (t.val+1) ∧ KeepsRegs [0,1,2] x.regs y.regs ∧
      y.ram = visit x.ram i t) := by
  have wide : ∀ {l : List Nat} {r s : Regs}, KeepsRegs l r s → (∀ a ∈ l, a ∈ [0,1,2]) →
      KeepsRegs [0,1,2] r s := fun h sub => h.mono sub
  have tail : ∀ {y : View}, y.pc = 0x201000 → y.regs[0] = exitOff t.val →
      KeepsRegs [0,1,2] x.regs y.regs →
      Code 2 y (fun z => z.pc = (if t.val = 15 then 0x201046 else 0x201008) ∧
        z.regs[0] = exitOff (t.val+1) ∧ KeepsRegs [0,1,2] x.regs z.regs ∧ z.ram = y.ram) := by
    intro y yp ya keep
    apply (visit_next yp ya).weaken
    rintro z ⟨zp,za,zk,zr⟩
    exact ⟨zp,za,keep.trans (wide zk (by simp)),zr⟩
  have front : ∀ {n : Nat} {R : View → Prop},
      (∀ y, y.pc = (if state x.ram t = 0 then 0x201000 else 0x201012) →
        y.regs[0] = exitOff t.val → y.regs[3] = entryAddr i →
        y.regs[1] = (state x.ram t).setWidth 64 → KeepsRegs [0,1,2] x.regs y.regs →
        y.ram = x.ram → Code n y R) → Code (3 + n) x R := by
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
        KeepsRegs [0,1,2] x.regs z.regs → z.ram = x.ram → Code n z R) → Code (3 + n) y R := by
    intro n R y yp ya yb cy k1 yr next
    apply (visit_parent yp ya yb).bind
    rintro z ⟨zp,zk,zr⟩
    rw [yr] at zp
    exact next z zp ((zk 0 (by decide) (by simp)).trans ya) ((zk 1 (by decide) (by simp)).trans cy)
      (k1.trans (wide zk (by simp))) (zr.trans yr)
  unfold visitCost visit
  by_cases s0 : state x.ram t = 0
  · simp only [ite_eq_left s0]
    show Code (3 + 2) x _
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
      show Code (3 + (3 + (3 + (3 + 2)))) x _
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
      show Code (3 + (3 + (3 + 2))) x _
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
    show Code (3 + (3 + 2)) x _
    apply front
    intro y yp ya yb cy k1 yr
    rw [ite_eq_right s0] at yp
    apply middle yp ya yb cy k1 yr
    intro z zp za _ k2 zr
    rw [ite_eq_right own] at zp
    apply (tail zp za k2).weaken
    rintro g ⟨gp,ga,gk,gr⟩
    exact ⟨gp,ga,gk,gr.trans zr⟩

theorem scan_run (left : Nat) (hl : left < 16) (pc : x.pc = 0x201008)
    (ax : x.regs[0] = exitOff (cursor left).val) (bx : x.regs[3] = entryAddr i) :
    Code (ProcessRun.Orphan.scanCost i (left+1) x.ram) x (fun y =>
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
    Code 3 x (fun y =>
      y.pc = (if parent (memStore x.ram (fieldAddr i 720) code) i = 0 then 0x201062 else 0x201056) ∧
      y.regs = x.regs ∧ y.ram = memStore x.ram (fieldAddr i 720) code) := by
  apply Code.atPc pc
  orphan_log_step ip201046 with [Form.store32X,bx,st,zext32_low]
  · first | exact slotWrite i (by decide) | exact directWrite i (by decide)
  · exact Allowed.status i code
  orphan_log_step ip20104d with [Direct.ProcessRun.cmpDword,bx,zero8]
  · exact read i (by decide)
  refine Code.jcc (Registry.PC.Mx.mark _ _ ip201054 rfl Registry.PC.Mx.unchanged) 0x201062 0x201056 (by decide +kernel) (by decide) (by decide) rfl ?_
  all_goals try direct_normalize
  apply Code.done
  refine ⟨?_,rfl,rfl⟩
  try simp only []
  first
    | exact je_branch _ _ _ _
    | (rw [je_branch]; rfl)

theorem finish_zombie (pc : x.pc = 0x201056) (bx : x.regs[3] = entryAddr i) :
    Code 2 x (fun y => y.pc = 0x201077 ∧ y.regs = x.regs ∧
      y.ram = memStore x.ram (fieldAddr i 688) 3#32) := by
  apply Code.atPc pc
  orphan_log_step ip201056 with [FsRecovery.Fork.storeImm32,bx,three32]
  · first | exact directWrite i (by decide) | exact slotWrite i (by decide)
  · exact Allowed.zombie i
  refine Code.jump (Registry.PC.Mx.mark _ _ ip201060 rfl Registry.PC.Mx.unchanged) 0x201077 (by decide +kernel) (by decide) rfl ?_
  exact .done ⟨rfl,rfl,rfl⟩

theorem finish_free (pc : x.pc = 0x201062) (bx : x.regs[3] = entryAddr i) :
    Code 2 x (fun y => y.pc = 0x201077 ∧ y.regs = x.regs ∧ y.ram = free x.ram i) := by
  apply Code.atPc pc
  orphan_log_step ip201062 with [bx,zero32]
  · first | exact slotWrite i (by decide) | exact directWrite i (by decide)
  · exact Allowed.release i
  orphan_log_step ip20106d with [FsRecovery.Fork.storeImm32,bx,zero32']
  · first | exact directWrite i (by decide) | exact slotWrite i (by decide)
  · exact Allowed.detach i
  apply Code.done
  refine ⟨rfl,rfl,?_⟩
  first | rfl | simp [free,detach,zero32,zero32']

theorem finish_run (pc : x.pc = 0x201046) (bx : x.regs[3] = entryAddr i)
    (st : x.regs[14] = code.setWidth 64) :
    Code 5 x (fun y => y.pc = 0x201077 ∧ y.regs = x.regs ∧ y.ram = finish x.ram i code) := by
  apply (finish_test pc bx st).bind (k := 2)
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
    Code 2 x (fun y => y.pc = 0x201008 ∧ y.regs[0] = exitOff 0 ∧
      KeepsRegs [0] x.regs y.regs ∧ y.ram = x.ram) := by
  apply Code.atPc pc
  orphan_log_step ip200ff7 with [start_rax]
  refine Code.jump (Registry.PC.Mx.mark _ _ ip200ffe rfl Registry.PC.Mx.unchanged) 0x201008 (by decide +kernel) (by decide) rfl ?_
  apply Code.done
  refine ⟨rfl,?_,?_,rfl⟩
  · first | rfl | simp
  · intro k hk free
    simp at free
    simp (disch := omega)

theorem orphanScan (pc : x.pc = 0x200ff7) (bx : x.regs[3] = entryAddr i)
    (st : x.regs[14] = code.setWidth 64) :
    Code (2 + (ProcessRun.Orphan.scanCost i 16 x.ram + 5)) x (fun y =>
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

end OrphanScan.Log
end Kernel.Proofs.Direct.SlotModel.FaultDispatch

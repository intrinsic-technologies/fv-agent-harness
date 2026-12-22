import Kernel.Proofs.NetRunRolePlan
import Kernel.Proofs.LoaderBoundaryColdPrepare

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RoleLoader.Cwd
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option pp.structureInstances false

abbrev word (m : Ram) (i : Fin 16) : BitVec 32 := memLoad m (proc i + 724) 32

def Own (i : Fin 16) (p : Addr) : Prop := Window (0x20d4e4 + 912*i.val) 4 p

variable {w : InitialWorld} {r : Role} {i j : Fin 16} {p : Addr} {m n : Ram}

omit [Kernel.Proofs.NetworkConfig] in
theorem Own.load {P : Addr → Prop} (f : Frame P m n) (h : ∀ p, Own i p → P p) :
    word n i = word m i := by
  have := proc_nat i
  have := i.isLt
  have addr : (proc i + 724).toNat = (proc i).toNat + 724 := addr_sum _ 724 (by omega)
  refine f.load ⟨by omega,by omega,?_⟩
  intro q lo hi
  apply h
  unfold Own Window
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem Own.check (hp : Own i p) : CheckKeep p := by
  have := i.isLt
  unfold Own Window at hp
  exact check_outside (by omega)

omit [Kernel.Proofs.NetworkConfig] in
theorem Own.args (hp : Own i p) : ExecKeep p := by
  have := i.isLt
  unfold Own Window at hp
  unfold ExecKeep ArgCopyKeep Window
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem Own.image (hp : Own i p) : ImageKeep i p := by
  have := i.isLt
  unfold Own Window at hp
  exact ImageKeep.low (by omega) (by rw [UserMap.count_nat]; unfold Window; omega)

omit [Kernel.Proofs.NetworkConfig] in
theorem Own.unmap (hp : Own i p) : OutsideUnmap i 0x123fef0 p := by
  have h := Own.image hp
  refine ⟨?_,h.2.1,h.2.2.1⟩
  have := i.isLt
  unfold Own Window at hp
  simp only [Window,BitVec.reduceToNat]
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem Own.stack (j : Fin 16) (hp : Own i p) : StackKeep j p := by
  have := i.isLt
  unfold Own Window at hp
  exact StackKeep.low j (by omega) (by unfold StackScratch Window; omega)

omit [Kernel.Proofs.NetworkConfig] in
theorem Own.tf (hp : Own i p) : TfKeep i p := by
  have := i.isLt
  have := proc_nat i
  have := tf_nat i
  unfold Own Window at hp
  unfold TfKeep Window
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem Own.tail (hp : Own i p) : OutsideTail i p := by
  have := i.isLt
  have := proc_nat i
  unfold Own Window at hp
  have low : ¬ Window 0x123fef0 16 p := by unfold Window; omega
  refine ⟨⟨low,?_⟩,?_⟩
  · unfold ContextRegion SavedRegion Window
    omega
  · unfold Window
    omega

omit [Kernel.Proofs.NetworkConfig] in
theorem Own.across (ne : j ≠ i) (hp : Own j p) : AcrossRole i p := by
  have := proc_nat j
  unfold Own Window at hp
  exact .inr (.inl ⟨j,ne,by unfold Window; omega⟩)

omit [Kernel.Proofs.NetworkConfig] in
theorem Own.pipes (hp : Own i p) : PipeKeep p := by
  have := i.isLt
  unfold Own Window at hp
  refine ⟨?_,?_,?_⟩
  · rintro ⟨k,d,hit⟩
    have := k.isLt
    have := d.isLt
    unfold Window at hit
    rw [fd_nat] at hit
    rcases Nat.lt_trichotomy i.val k.val with lt | eq | gt
    · omega
    · omega
    · omega
  · unfold FsRun.PipeArea
    omega
  · unfold Window
    omega

omit [Kernel.Proofs.NetworkConfig] in
theorem Own.directory (ne : i.val ≠ 1) (hp : Own i p) : DirectoryKeep p := by
  have := i.isLt
  unfold Own Window at hp
  unfold DirectoryKeep Window
  rcases Nat.lt_or_gt_of_ne ne with lt | gt <;> omega

section Init

variable {x t u : View}

omit [Kernel.Proofs.NetworkConfig] in
theorem invoke (init : Initialized w r t u) (call : InitCall w r x t) (img : Image w r x.ram) :
    LoaderBoundary.Direction.LowGuard 20 u (fun y => Validating w r x y ∧ word y.ram r.slot = 0) := by
  apply LoaderBoundary.Direction.LowGuard.ofDirect
  refine (LoaderBoundary.Direction.Checked.RoleLoader.Cold.invoke_image init call img).bind (m := 13)
    fun v post => ?_
  refine (LoaderBoundary.Direction.Checked.RoleLoader.Cold.validate_call post.1).weaken fun y c => ?_
  have stack : Frame (fun p => ¬ Window 0x123ff48 88 p) u.ram y.ram := by
    refine (post.2.mono ?_).trans (c.frame.mono ?_)
    all_goals intro p hp; unfold Window at hp ⊢; omega
  refine ⟨c.start post.1 post.2 init call,(Own.load stack ?_).trans init.cwd⟩
  intro p hp
  have := r.slot.isLt
  unfold Own Window at hp
  unfold Window
  omega

theorem prepare (r : Role) (pc : x.pc = r.start) (sp : x.regs[4] = 0x123ffd0)
    (d : RoleData w r.slot.val x.ram) :
    LoaderBoundary.Direction.LowGuard 6330 x (fun y => (Validating w r x y ∧ RoleData w (r.slot.val+1) y.ram) ∧
      word y.ram r.slot = 0) := by
  have proof : LoaderBoundary.Direction.LowGuard 6330 x (fun y => Validating w r x y ∧ word y.ram r.slot = 0) := by
    refine (LoaderBoundary.Direction.begin_role r pc sp (d.images r)).bind (k := 6299) fun t call => ?_
    obtain ⟨layout,code,rows⟩ := call.inputs d.layout d.code d.rows
    refine (RoleLoader.Journal.proc_init_boot call layout code rows).bind (k := 20) fun _ init => ?_
    exact invoke init call (d.images r)
  exact (LoaderBoundary.Direction.LowGuard.present proof d.present).weaken fun _ h =>
    ⟨⟨h.1.1,h.1.1.data d h.2⟩,h.1.2⟩

end Init

section Load
open Registry ProcRecovery
open LoaderBoundary (RoleWrites MappedImage)

variable {x y z t : View}

omit [Kernel.Proofs.NetworkConfig] in
theorem validated (ok : Validated w r y z) (h : LoadReady w r z t) (own : word y.ram r.slot = 0) :
    word t.ram r.slot = 0 := by
  obtain ⟨_,setup,call⟩ := h.calls
  have f := ((ok.frame.mono fun _ hp => Own.check hp).trans
    (setup.frame.mono fun _ hp => Own.args hp)).trans
    (call.frame.mono fun _ hp => Own.unmap (i := r.slot) hp)
  exact (Own.load f (fun _ hp => hp)).trans own

theorem validateEntry (hw : valid w) (c : Validating w r x y)
    (d : RoleData w (r.slot.val+1) y.ram) (own : word y.ram r.slot = 0) :
    PC.High.Guard w (fun _ => False) RoleWrites (validateLoadCost w r) y
      (fun t => RetainedElf w r x t ∧ Load.Entry t.ram 0x123ff50 ∧ word t.ram r.slot = 0) := by
  have check := ProcRecovery.Cold.High.Validate.bootCovered
    (D := fun _ => False) (J := RoleWrites) hw c.caller c.module d.present
  unfold validateLoadCost
  refine (PC.High.Guard.present check d.present).bind ?_
  rintro z ⟨⟨ok,entry⟩,pres⟩
  have post := after_validation d ok pres
  have call := LoaderBoundary.Direction.enter_load ok.pc ok.result ok.sp (ok.bp.trans c.bp)
    (ok.bx.trans c.bx) (ok.r14.trans c.namePtr) post.code ok.valid ok.image post.layout
    post.counters.current post.memory post.rows pres
  exact PC.High.Guard.ofGuard (call.weaken fun _ h =>
    ⟨retained_elf c ok post h,entry.ready h,validated ok h own⟩)

theorem afterLoad (hw : valid w) (h : RetainedElf w r x y)
    (out : Load.BootPost r.slot 0x123fef0 0x123ff50 y z)
    (pres : Present z.ram) (own : word y.ram r.slot = 0) :
    PC.High.Guard w (fun _ => False) RoleWrites stackCost z
      (fun t => Load.AfterStack w r x z t ∧ word t.ram r.slot = 0) := by
  have d := h.data.image_frame (out.frame.mono fun _ => ImageKeep.load)
    out.space.tree out.space.backed pres
  obtain ⟨regs,info⟩ := h.toLoadingElf.restore out.sp out.bp out.bx out.r14
  have input := h.toLoadingElf.stack_input out.frame d.layout out.space.tree out.space.backed
  have log : StackLog r.slot RoleWrites := StackLog.of_slot fun _ hp => ⟨r,hp⟩
  have run := ProcRecovery.Cold.High.Load.mapStackKept (D := fun _ => False)
    hw (by decide) boot_stack out.pc out.result regs info input log
  refine run.weaken fun _ pair => ⟨⟨h.mapped out.frame d pair.1,pair.2,pair.1.state.tree⟩,?_⟩
  have f := ((out.frame.mono fun _ => ImageKeep.load).trans pair.1.state.boot_frame).mono
    fun _ hp => Own.image (i := r.slot) hp
  exact (Own.load f (fun _ hp => hp)).trans own

theorem stackMap (hw : valid w) (h : RetainedElf w r x y)
    (entry : Load.Entry y.ram 0x123ff50) (own : word y.ram r.slot = 0) :
    PC.High.Guard w (fun _ => False) RoleWrites (Load.cost r.slot y.ram 0x123ff50 + stackCost)
      y (fun t => MappedImage w r x t ∧ word t.ram r.slot = 0) := by
  obtain ⟨_,ready⟩ := h.ready
  have run : PC.High.Guard w (fun _ => False) RoleWrites (Load.cost r.slot y.ram 0x123ff50) y
      (Load.BootPost r.slot 0x123fef0 0x123ff50 y) :=
    (ProcRecovery.Cold.Load.boot (D := fun _ => False) hw ready.caller ready.image).logMono
      (fun _ _ write => ⟨r,Load.journal_slot write⟩)
  refine (PC.High.Guard.present run ready.caller.present).bind ?_
  rintro z ⟨out,pres⟩
  exact (afterLoad hw h out pres own).weaken fun _ a => ⟨⟨y,h,entry,z,out,a.1⟩,a.2⟩

end Load

section Stack
open Kernel.Spec.PageTable Registry.PC.High
open LoaderBoundary (RoleWrites)

variable {x t y z : View}

abbrev Keep (r : Role) (m n : Ram) :=
  Frame (Own r.slot) m n ∧ Frame (SlotInit.pages r.slot) m n

theorem nameCall (h : MappedRole w r x t) :
    LoaderBoundary.Direction.Guard 9 t (fun y =>
      StackState w r x y.ram ∧
      StackCopy r.slot 0x103fefff0 0x210b20 (bump (r.nameSize+1)) 0x201797 y ∧
      y.regs[14] = 0x103fefff0 ∧ Keep r t.ram y.ram) := by
  refine (LoaderBoundary.Direction.Checked.RoleLoader.Journal.string_call h.pc h.regs h.args).weaken ?_
  rintro y ⟨call,ptr,mem⟩
  refine ⟨by rw [mem]; exact h.state.push _,call,ptr,?_⟩
  have edits : Frame (StackKeep r.slot) t.ram y.ram := by
    rw [mem]
    refine Frame.afterWrite _ _ _ (Frame.refl _) (by decide) ?_
    intro p hp lo hi
    exact hp.1 (.inl (by
      simp only [BitVec.reduceToNat] at lo hi
      unfold Window
      omega))
  exact ⟨edits.mono fun _ hp => Own.stack r.slot hp,edits.mono fun _ => StackKeep.pages r.slot⟩

theorem nameReturn (a : StackState w r x y.ram) (ptr : y.regs[14] = 0x103fefff0)
    (frame : Keep r m y.ram)
    (out : CopiedBuffer w r x 0x103fefff0 0x210b20 (bump (r.nameSize+1)) 0x201797 y z) :
    LoaderBoundary.Direction.Guard 2 z (fun u => NamePlaced w r x u ∧ Keep r m u.ram) := by
  have tables := (copy_kept out.copy).mono (fun _ => StackKeep.pages r.slot)
  have bytes : Frame (Own r.slot) y.ram z.ram :=
    (copy_kept out.copy).mono (fun _ hp => Own.stack r.slot hp)
  refine (LoaderBoundary.Direction.Checked.RoleLoader.Journal.string_back out.copy.pc
    out.copy.result).weaken ?_
  rintro u ⟨pc,regs,ram⟩
  refine ⟨⟨pc,⟨?_,?_,?_⟩,?_,?_,?_⟩,?_⟩
  · rw [regs]; exact out.regs.sp
  · rw [regs]; exact out.regs.bp
  · rw [regs]; exact out.regs.bx
  · rw [regs,out.copy.r14,ptr]
  · rw [ram]; exact out.state
  · rw [ram]; exact ⟨y.ram,tables,placed_name a out.copy⟩
  · rw [ram]; exact ⟨frame.1.trans bytes,frame.2.trans tables⟩

abbrev StackGuard (w : InitialWorld) (r : Role) :=
  Guard w (fun _ => False) (StackJournal r.slot RoleWrites)

theorem copyName (hw : valid w) (h : MappedRole w r x t) :
    ∃ steps, StackGuard w r steps t (fun z => NamePlaced w r x z ∧ Keep r t.ram z.ram) := by
  have fit : OnStack 0x103fefff0 (bump (r.nameSize+1)) := by unfold OnStack; cases r <;> decide
  have src : ArgBuffer 0x210b20 (bump (r.nameSize+1)) := by unfold ArgBuffer; cases r <;> decide
  obtain ⟨n,run⟩ := Journal.place_buffer (ret := 0x201797) hw h.pages fit src (by decide)
    (RoleWrites.safe hw) (fun _ _ hp => ⟨r,hp⟩)
  refine ⟨9+(n+2),?_⟩
  refine (Guard.ofGuard (nameCall h)).bind (k := n+2) ?_
  rintro y ⟨a,call,ptr,frame⟩
  exact (run a call frame.2).bind fun _ out => Guard.ofGuard (nameReturn a ptr frame out)

theorem copyVector (hw : valid w) (pages : StackPages r.slot 256 m) :
    ∃ steps, ∀ {x y : View}, NamePlaced w r x y → Keep r m y.ram →
      StackGuard w r steps y (fun z => VectorPlaced w r x z ∧ Keep r m z.ram) := by
  have fit : OnStack 0x103feffc0 48 := by unfold OnStack; decide
  have src : ArgBuffer 0x211c20 48 := by unfold ArgBuffer; decide
  obtain ⟨n,run⟩ := Journal.place_buffer (ret := 0x20195e) hw pages fit src (by decide)
    (RoleWrites.safe hw) (fun _ _ hp => ⟨r,hp⟩)
  refine ⟨37+n,?_⟩
  intro x y a frame
  refine (Guard.ofGuard (Journal.vector_request a frame.2)).bind (k := n) ?_
  rintro t ⟨state,call,tables,mem⟩
  have kept : Frame (Own r.slot) y.ram t.ram := by
    rw [mem]
    exact (vec_frame _).mono fun _ hp => (Own.stack r.slot hp).1
  apply (run state call tables).weaken
  intro z out
  have last := copy_kept out.copy
  exact ⟨vector_placed out mem,(frame.1.trans kept).trans
    (last.mono fun _ hp => Own.stack r.slot hp),
    tables.trans (last.mono fun _ => StackKeep.pages r.slot)⟩

end Stack

section Finish
open Journal
open LoaderBoundary.Direction (Guard)

variable {a x t y z : View}

theorem prepareReturn (h : VectorPlaced w r x t) :
    Guard resetCost t (fun v => Present v.ram ∧ Frame (FinishKeep r.slot) t.ram v.ram ∧
      Frame (Own r.slot) t.ram v.ram ∧
      ∃ (a y : View), PopFrame r.slot (memLoad t.ram 0x123ff50 64) 0x103feffc0 a v ∧
        Frame (OutsideTail r.slot) y.ram v.ram) := by
  have clear := LoaderBoundary.Direction.Checked.RoleLoader.Journal.clear_tf
    h.pc h.ok h.regs h.state.info
  unfold resetCost
  refine (guard_present clear h.state.data.present).bind ?_
  rintro y ⟨post,pres⟩
  have frame : Frame (FinishKeep r.slot) t.ram y.ram := post.frame.mono fun _ => FinishKeep.clear
  have own : Frame (Own r.slot) t.ram y.ram := post.frame.mono fun _ hp => Own.tf hp
  have d := h.state.data.finish frame pres
  have saved := h.state.saved.frame (post.frame.mono fun _ => TfKeep.saved)
  obtain ⟨a,words⟩ := saved.commit
  have top := (post.frame.load (a := 0x123ff10) (n := 64) (TfKeep.top r.slot)).trans h.top
  have tail := reset_context post.pc post.regs.sp post.regs.bp post.regs.bx post.entry
    post.info top post.zero saved.root rfl saved.lo saved.hi d.code d.counters words
  refine (guard_present tail pres).weaken ?_
  rintro z ⟨⟨out,f⟩,back⟩
  exact ⟨back,frame.trans (f.mono fun _ => FinishKeep.tail),
    own.trans (f.mono fun _ hp => Own.tail hp),a,y,out,f⟩

theorem returnRole (h : VectorPlaced w r x t)
    (f : Frame (FinishKeep r.slot) t.ram z.ram) (own : Frame (Own r.slot) t.ram z.ram)
    (pres : Present z.ram)
    (out : BootTail r.slot (memLoad t.ram 0x123ff50 64) 0x103feffc0 a y z) :
    Guard 13 z (fun u => RoleInstalled w r x u ∧ Frame (FinishKeep r.slot) t.ram u.ram ∧
      Frame (Own r.slot) t.ram u.ram) := by
  have saved := f.mono fun _ => FinishKeep.caller r.slot
  have ret := saved.load (a := 0x123ff98) (n := 64) (by simp [Inside,Window]; intros; omega)
  have words := h.state.saved.words.frame
    (saved.mono (fun _ hp => by unfold Window at hp ⊢; omega))
  apply (LoaderBoundary.Direction.Checked.RoleLoader.Journal.complete_role (r := r)
    out.returned.pc out.returned.sp (ret.trans h.state.saved.ret)
    out.returned.success words).weaken
  intro u rest
  exact ⟨h.installed f pres out rest,by rw [rest.mem]; exact f,by rw [rest.mem]; exact own⟩

theorem finish (h : VectorPlaced w r x t) :
    Guard finishCost t (fun u => RoleInstalled w r x u ∧ Frame (FinishKeep r.slot) t.ram u.ram ∧
      Frame (Own r.slot) t.ram u.ram) := by
  refine (prepareReturn h).bind (m := 20) ?_
  rintro v ⟨pres,f,own,a,y,pop,tail⟩
  refine (LoaderBoundary.Direction.Checked.UserCopy.Boot.restoreAt
    (ret := 0x2016c0) Registry.PC.Checked.RoleLoader.commit_pops pop.pc pop.stack
    boot_stack.saved (by decide) pop.saved).bind (m := 13) fun z out => ?_
  exact returnRole h (by rw [out.mem]; exact f) (by rw [out.mem]; exact own)
    (by rw [out.mem]; exact pres) (pop.returned (a := y) out tail)

end Finish

section Commit
open Registry.PC.High

variable {x t : View}

theorem commit (hw : valid w) (h : MappedRole w r x t) :
    ∃ steps, StackGuard w r steps t (fun u =>
      (RoleInstalled w r x u ∧ Frame (Own r.slot) t.ram u.ram) ∧
        Frame (SlotInit.pages r.slot) t.ram u.ram) := by
  obtain ⟨n,first⟩ := copyName hw h
  obtain ⟨k,next⟩ := copyVector (r := r) hw h.pages
  refine ⟨n+(k+finishCost),first.bind (k := k+finishCost) ?_⟩
  rintro y ⟨placed,frame⟩
  refine (next placed frame).bind (k := finishCost) ?_
  rintro v ⟨vector,f⟩
  apply Guard.ofGuard
  apply (finish vector).weaken
  rintro u ⟨out,edits,own⟩
  exact ⟨⟨out,f.1.trans own⟩,f.2.trans (edits.mono fun _ => FinishKeep.pages r.slot)⟩

end Commit

end Kernel.Proofs.Direct.RoleLoader.Cwd

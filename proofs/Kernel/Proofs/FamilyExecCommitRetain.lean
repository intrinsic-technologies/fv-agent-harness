import Kernel.Proofs.FamilyExecCommitSource
import Kernel.Proofs.RunServiceExit

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Direct.ProcessRun (Regs entryAddr)
open Direct.FsRun (Records poolWords TableBytes)
open SlotModel.FsRecovery.Close (Exit)
open SlotModel.ProcessRun.ExecPre (strOffset Vectors ExecFrame ExecArgs)
open Assembly.Slice (ResourceBytes)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {m r m₀ : Ram} {rs : Regs} {x y z t : View} {i : Fin 16} {p : Addr}
  {argv envp ss : List (List UInt8)} {s : List UInt8} {n : Nat}

theorem execStringBound (hit : ss[n]? = some s) :
    strOffset ss n + s.length + 1 ≤ strOffset ss ss.length := by
  induction ss generalizing n with
  | nil => simp at hit
  | cons a as ih =>
    cases n with
    | zero =>
      have eq : a = s := by simpa using hit
      subst a
      simp [strOffset]
    | succ n =>
      have earlier := ih (n := n) (by simpa using hit)
      simp [strOffset] at earlier ⊢
      omega

theorem execVectorsThrough (h : Vectors m argv envp)
    (fr : Frame (Window 0x210b10 0x1110) m r) : Vectors r argv envp := by
  have block : Inside (Window 0x210b10 0x1110) 0x210b10 0x1110 :=
    ⟨by decide,by decide,fun _ lo hi => ⟨lo,hi⟩⟩
  have argc : memLoad r 0x210b10 32 = memLoad m 0x210b10 32 :=
    fr.load ⟨by decide,by decide,fun _ lo hi => ⟨lo,Nat.lt_of_lt_of_le hi (by decide)⟩⟩
  refine ⟨argc.trans h.argc,(fr.load (n := 32) (block.sub 4 4 (by decide))).trans h.envc,
    (fr.load (n := 64) (block.sub 8 8 (by decide))).trans h.len,h.small,h.fits,?_⟩
  intro k str hit
  obtain ⟨off,bytes,nul⟩ := h.strings k str hit
  have hk := (List.getElem?_eq_some_iff.mp hit).choose
  rw [List.length_append] at hk
  have := h.small
  have fit := Nat.le_trans (execStringBound hit) h.fits
  have pos : (0x211b20 + BitVec.ofNat 64 (8*k)).toNat = 0x211b20 + 8*k :=
    addr_sum _ _ (by simp only [BitVec.reduceToNat]; omega)
  have inside : Inside (Window 0x210b10 0x1110) (0x211b20 + BitVec.ofNat 64 (8*k)) 8 :=
    ⟨by omega,by omega,fun _ lo hi => by unfold Window; omega⟩
  have same (j : Nat) (le : j ≤ str.length) :
      let q := 0x210b20 + BitVec.ofNat 64 (strOffset (argv ++ envp) k + j)
      peek r q = peek m q := by
    apply fr
    unfold Window
    rw [addr_sum _ _ (by simp only [BitVec.reduceToNat]; omega)]
    simp only [BitVec.reduceToNat]
    omega
  refine ⟨(fr.load (n := 64) inside).trans off,?_,(same _ (Nat.le_refl _)).trans nul⟩
  intro j c atJ
  have hj := (List.getElem?_eq_some_iff.mp atJ).choose
  exact ⟨(bytes j c atJ).1,(same j (by omega)).trans (bytes j c atJ).2⟩

structure ExecSaved (rs : Regs) (m₀ m : Ram) : Prop where
  frame : ExecFrame rs m₀ m
  ret : memLoad m 0x123ff18 64 = 0x200cae
  args : ExecArgs m

theorem ExecSaved.ofReady (h : ExecPre.Ready i rs m₀ x) : ExecSaved rs m₀ x.ram :=
  ⟨h.frame,h.ret,h.args⟩

theorem ExecSaved.keep (h : ExecSaved rs m₀ m) (fr : Frame ExecCommitBytes m r) :
    ExecSaved rs m₀ r := by
  obtain ⟨argv,envp,vectors⟩ := h.args
  refine ⟨?_,?_,argv,envp,execVectorsThrough vectors (fr.mono fun _ hp => .inl hp)⟩
  · intro q hq
    refine (fr q (.inr (.inr ?_))).trans (h.frame q hq)
    unfold Window at hq ⊢
    omega
  · refine (fr.load ⟨by decide,by decide,?_⟩).trans h.ret
    intro q lo hi
    right; right
    simp only [BitVec.reduceToNat] at lo hi
    unfold Window
    omega

theorem ExecCommitBytes.input (hp : ExecCommitBytes p) : Inputs p := by
  apply SlotModel.Workspace.input
  unfold ExecCommitBytes ProcRecovery.scratch Window at hp
  unfold SlotModel.Workspace
  omega

def ExecCallerBytes (p : Addr) : Prop :=
  Window 0x20d000 0x210 p ∨ (∃ v : Fin 16, Window (0x20d210 + 912*v.val) 776 p) ∨
    RunService.DriverWord p ∨ BootPT.area p ∨ Window 0x123fea0 0x160 p

theorem ExecCallerBytes.input (hp : ExecCallerBytes p) : Inputs p := by
  rcases hp with low | ⟨v,proc⟩ | driver | area | stack
  · exact Records.input (by unfold Records; unfold Window at low; omega)
  · exact Records.input (by unfold Records; unfold Window at proc; omega)
  · exact driver.input
  · exact Direct.Inputs.tables area
  · exact SlotModel.Workspace.input (.inr (.inl (by unfold Window at stack; omega)))

theorem execResourceBytes (hp : ResourceBytes p) : ExecCallerBytes p := by
  rcases hp with root | ⟨v,hv⟩
  · exact .inl (by unfold Window at root ⊢; omega)
  · exact .inr (.inl ⟨v,by unfold Direct.UserAlloc.brkArea Window at hv; unfold Window; omega⟩)

theorem execCallerPush (m : Ram) (ret : Addr) :
    Frame ExecCallerBytes m (memStore m 0x123fe98 ret) := by
  refine Frame.afterWrite _ _ _ (.refl _) (by decide) ?_
  intro p hp lo hi
  simp only [BitVec.reduceToNat] at lo hi
  rcases hp with low | ⟨v,proc⟩ | driver | area | stack
  · unfold Window at low; omega
  · unfold Window at proc; omega
  · have := driver.range; omega
  · unfold BootPT.area at area; omega
  · unfold Window at stack; omega

theorem ImageAt.callerFrame (h : ImageAt i z t) (call : SweepAt i x y)
    (out : Exit y true 0x123fe98 0x201c26 i poolWords z) : Frame ExecCallerBytes x.ram t.ram := by
  have before : Frame ExecCallerBytes x.ram y.ram := by
    rw [call.ram]
    exact execCallerPush _ _
  rw [h.ram]
  refine (before.trans ?_).trans (execCallerPush _ _)
  intro p hp
  rcases hp with low | proc | driver | area | stack
  · exact out.effect.low execSweepRoom p (by unfold Window at low; omega)
  · exact out.effect.proc execSweepRoom p proc
  · have := driver.range
    apply out.effect.frame execSweepRoom
    refine ⟨.inl ?_,.inr (by omega),fun _ => .inr (by omega),.inr (by omega),
      fun _ => .inr (by omega)⟩
    simp only [BitVec.reduceToNat]
    omega
  · apply out.effect.stack execSweepRoom
    unfold BootPT.area at area
    simp only [BitVec.reduceToNat]
    omega
  · apply out.effect.stack execSweepRoom
    unfold Window at stack
    simp only [BitVec.reduceToNat]
    omega

structure ImageCommitStart (i : Fin 16) (u : View) : Prop where
  pc : u.pc = 0x2016d0
  sp : u.regs[4] = 0x123fe98
  bp : u.regs[5] = 0x123ff10
  bx : u.regs[3] = entryAddr i
  arg : u.regs[7] = entryAddr i
  src : u.regs[6] = 0x123fec0
  info : u.regs[2] = 0x123fea8
  ret : memLoad u.ram 0x123fe98 64 = 0x201c36

theorem ImageAt.actual {u : View} (h : ImageAt i z t) (mt : Matches t u) :
    ImageCommitStart i u := by
  refine ⟨mt.pc.trans h.pc,?_,?_,?_,?_,?_,?_,(mt.mem.load (by direct_bounds)).trans h.ret⟩
  all_goals rw [mt.regs]
  all_goals first | exact h.sp | exact h.bp | exact h.bx | exact h.arg | exact h.src | exact h.info

theorem ExecLoadData.actual {u : View} (h : ExecLoadData t.ram n) (mt : Matches t u) :
    ExecLoadData u.ram n :=
  h.frame (mt.mem.mono fun _ hp => ExecCommitBytes.input hp)
    (sizes_of_table (mt.mem.mono fun _ hp => Records.input (TableBytes.records hp)))

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family

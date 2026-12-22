import Kernel.Proofs.FamilyExecCommitOwner

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.RoleLoader (Context ContextRegion SavedRegion proc_nat)
open Direct.UserAlloc (brkArea)
open Kernel.Proofs.Direct.SlotModel.SysTransition (GuardBytes slotNum current_load same_current)
open Kernel.Proofs.Registry.PC
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Fin 16}
  {a b d c f : PlatformState} {k j n l t u cost : Nat} {ip p entry sp : Addr}
  {m r : Ram} {Q : View → Prop}

theorem CommitEntry.guards (cut : CommitEntry w e sig b k i ip j a) :
    Frame GuardBytes (traceWith e sig b k).cpu.external a.cpu.external := by
  apply cut.frame.mono
  intro q h
  refine ⟨h.input,h.outside i,?_⟩
  unfold ExecPre.ExecPreScratch
  rcases h with cur | ⟨_,role⟩ <;> unfold Window at * <;> omega

theorem CommitEntry.current (cut : CommitEntry w e sig b k i ip j a) :
    Schedule.current a.cpu.external = (slotNum i).setWidth 32 := by
  obtain ⟨_,_,_,ent,_⟩ := cut.route
  rw [Schedule.current,current_load,same_current cut.guards,ent.origin.current]
  exact (by decide +kernel : ∀ v : Fin 16,
    v.val.toUInt32.toBitVec = (slotNum v).setWidth 32) i

theorem ExecIndexed.checks (idx : ExecIndexed w e sig b i j a d.cpu.external t c)
    (v : ExecVectors w e sig b i j a n u d) (cut : CommitEntry w e sig b k i ip j a) :
    memLoad c.cpu.external 0x20d1f8 32 = (view c).regs[0].setWidth 32 ∧
    memLoad c.cpu.external 0x20d1f0 32 = (view c).regs[0].setWidth 32 := by
  have slot : (view c).regs[0] = slotNum i := idx.slot.trans
    ((by decide +kernel : ∀ v : Fin 16, bump v.val = slotNum v) i)
  rw [slot]
  have fr := v.toExecStackState.header
  constructor
  · refine (idx.frame.load ?_).trans ((fr.load ?_).trans cut.peers.owned)
    · exact ⟨by decide,by decide,fun _ lo hi => .inr (.inl ⟨lo,hi⟩)⟩
    · refine ⟨by decide,by decide,fun _ lo hi => .inl ?_⟩
      simp only [BitVec.reduceToNat] at lo hi
      unfold Window; omega
  · refine (idx.frame.load ?_).trans ((fr.load ?_).trans cut.current)
    · refine ⟨by decide,by decide,fun _ lo hi => .inl (.inl ?_)⟩
      simp only [BitVec.reduceToNat] at lo hi
      unfold Window; omega
    · refine ⟨by decide,by decide,fun _ lo hi => .inl ?_⟩
      simp only [BitVec.reduceToNat] at lo hi
      unfold Window; omega

def ExecRestoreBytes (i : Fin 16) (p : Addr) : Prop :=
  ExecResetBase p ∨ (∃ v : Fin 16, v ≠ i ∧ Window (0x20d210 + 912*v.val) 760 p) ∨
    Window 0x123fe60 0xf0 p

omit [Kernel.Proofs.NetworkConfig] in
theorem ExecRestoreBytes.reset (hp : ExecRestoreBytes i p) : ExecResetKeep i p := by
  rcases hp with h | h | h
  · exact .inl h
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))

omit [Kernel.Proofs.NetworkConfig] in
theorem ExecRestoreBytes.input (hp : ExecRestoreBytes i p) : Inputs p := hp.reset.input

omit [Kernel.Proofs.NetworkConfig] in
theorem ExecRestoreBytes.owner (hp : ExecRestoreBytes i p) : ¬ Window 0x20d1f8 4 p := by
  unfold Window
  rcases hp with (h | ⟨v,h⟩ | h | h | h) | ⟨v,_,h⟩ | h
  · unfold Window at h; omega
  · unfold Window at h; omega
  · have := h.range; omega
  · rcases h with (h | h) | ⟨j,h⟩ | ⟨j,h⟩ | ⟨j,h⟩
    all_goals first | omega | (unfold Window at h; omega)
  · unfold BootPT.area at h; omega
  · unfold Window at h; omega
  · unfold Window at h; omega

def ExecOwnerRam (m r : Ram) : Prop :=
  Frame Inputs (memStore (memStore m 0x20d1f8 0xffffffff#32) 0x123fe48 0x20185a#64) r

omit [Kernel.Proofs.NetworkConfig] in
theorem ExecOwnerRam.frame (h : ExecOwnerRam m r) (i : Fin 16) :
    Frame (ExecRestoreBytes i) m r := by
  have clear : Frame (ExecRestoreBytes i) m (memStore m 0x20d1f8 0xffffffff#32) :=
    Frame.afterWrite _ _ _ (.refl _) (by decide) fun _ hp lo hi => hp.owner ⟨lo,hi⟩
  exact (clear.trans ((execResetPush i _ 0x20185a).mono fun _ hp => hp.reset)).trans
    (Frame.mono h fun _ hp => hp.input)

omit [Kernel.Proofs.NetworkConfig] in
theorem ExecOwnerRam.breaks (h : ExecOwnerRam m r) : ExecBreaks m r := by
  intro v
  have clear : Frame (brkArea v) m (memStore m 0x20d1f8 0xffffffff#32) := by
    refine Frame.afterWrite _ _ _ (.refl _) (by decide) ?_
    intro q hp lo hi
    unfold brkArea Window at hp
    simp only [BitVec.reduceToNat] at lo hi
    omega
  exact .inl ((clear.trans (execResetBreak (execResetPush v _ 0x20185a) v)).trans
    (Frame.mono h fun _ hp => ExecHeader.input (.resource (.inr ⟨v,.inr (.inr hp)⟩))))

omit [Kernel.Proofs.NetworkConfig] in
theorem ExecOwnerRam.context (h : ExecOwnerRam m r) (ctx : Context m i entry sp) :
    Context r i entry sp := by
  have base := proc_nat i
  apply ctx.frame
  refine Frame.trans ?_ (Frame.mono h fun _ hp => execContextInput hp)
  refine Frame.afterWrite _ _ _ (Frame.afterWrite _ _ _ (.refl _) (by decide) ?_)
    (by decide) ?_
  all_goals
    intro q hp lo hi
    unfold ContextRegion SavedRegion Window at hp
    simp only [BitVec.reduceToNat] at lo hi
    omega

omit [Kernel.Proofs.NetworkConfig] in
theorem ExecOwnerRam.unowned (h : ExecOwnerRam m r) : Schedule.owner r = 0xffffffff := by
  unfold Schedule.owner
  refine (Frame.load h (by direct_bounds)).trans ?_
  rw [read_past _ _ _ _ _ (by decide),read_back _ _ _ (by decide) (by decide)]
  rfl

theorem ExecKernelVisit.finishLeafPlan (v : ExecKernelVisit w e sig b i j a t d)
    (hb : Booted pin w e b) (proof : PhysicalJournal.Cert cost (view d) Q)
    (preserve : ∀ {z y}, Q z → Matches z y →
      Frame ExecResetBase d.cpu.external y.ram ∧ ExecBreaks d.cpu.external y.ram) :
    Resume.PlanCost e sig (ExecStackTick i w e sig) cost t d
      (fun l f => ExecKernelVisit w e sig b i j a l f ∧ ∃ z, Q z ∧ Matches z (view f)) := by
  have plan := Avoid.followOther (i := t)
    (Direct.NetRun.DenialVisit.Widen.input (fun _ hp => Journal.kept_input hp))
    (kernelHandler (sig := sig) hb.2.1) v.selected.ready v.selected.kernel proof (.refl _)
  apply (plan.history.map (Q := ExecStackTick i w e sig) fun _ _ _ _ _ h => .inl h).weaken
  rintro l f ⟨path,_,ready,kernel,kept,data,_,z,post,mt⟩
  obtain ⟨fr,brk⟩ := preserve post mt
  have steps := path.map (Q := KernelChecked w e sig) fun _ _ _ _ _ s => s.1.1.kernel
  have sel := v.selected
  have tables : Frame BootPT.area d.cpu.external f.cpu.external :=
    fr.mono fun _ hp => .inr (.inr (.inr (.inr hp)))
  have selected : Selected w e i f :=
    ⟨ready,kernel,sel.system.transfer kept.regs,ready.image sel.image tables,
      kept.root.trans sel.root,KernelChecked.memory steps sel.ready ready kept sel.memory,
      by rw [data.debugctl]; exact sel.off⟩
  have advance := path.map (Q := ExecAdvance w e sig b) fun _ _ _ _ _ s => execLeafAdvance s hb.1
  exact ⟨v.resetAdvance hb advance selected data fr brk,z,post,mt⟩

structure ExecRestoring (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i : Fin 16) (j : Nat) (a : PlatformState) (m : Ram)
    (l : Nat) (f : PlatformState) : Prop extends ExecKernelVisit w e sig b i j a l f where
  context : Context f.cpu.external i (memLoad m 0x123fea8 64) (memLoad m 0x123fe60 64)
  unowned : Schedule.owner f.cpu.external = 0xffffffff
  frame : Frame (ExecRestoreBytes i) m f.cpu.external

theorem ExecIndexed.ownerPlan (idx : ExecIndexed w e sig b i j a d.cpu.external t c)
    (v : ExecVectors w e sig b i j a n u d) (cut : CommitEntry w e sig b k i ip j a) :
    Resume.PlanCost e sig (ExecStackTick i w e sig) 7 t c
      (fun l f => ExecRestoring w e sig b i j a d.cpu.external l f ∧ ExecSegCall i (view f)) := by
  obtain ⟨_,_,_,here,_,_,_⟩ := cut.history
  obtain ⟨owned,cur⟩ := idx.checks v cut
  have run := execOwnerCall idx.pc owned cur idx.regs idx.info
  have ram : ∀ {z y : View}, z.ram =
      memStore (memStore (view c).ram 0x20d1f8 0xffffffff#32) 0x123fe48 0x20185a#64 →
      Matches z y → ExecOwnerRam c.cpu.external y.ram := by
    intro z y eq mt
    have keep := mt.mem
    rw [eq] at keep
    exact keep
  have plan := idx.toExecKernelVisit.finishLeafPlan here.boot run fun post mt =>
    ⟨((ram post.2 mt).frame i).mono (fun _ => .inl),(ram post.2 mt).breaks⟩
  apply plan.weaken
  rintro l f ⟨next,z,⟨call,eq⟩,mt⟩
  have kept := ram eq mt
  exact ⟨⟨next,kept.context idx.context,kept.unowned,
    (idx.frame.mono fun _ hp => ExecRestoreBytes.reset hp).trans (kept.frame i)⟩,call.actual mt⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family

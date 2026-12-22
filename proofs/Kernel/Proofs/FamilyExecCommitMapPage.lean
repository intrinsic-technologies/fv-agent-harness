import Kernel.Proofs.FamilyExecCommitMapSites
import Kernel.Proofs.FamilyVmMapLoggedPhysPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.FsRun (TableBytes)
open Direct.RoleLoader (StackRegs StackPages StackCall stackPage stack_small stack_far exec_stack)
open Direct.UserMap (LivePage offMap bottom count_nat)
open Kernel.Proofs.Direct.SlotModel.Selected (MapPhysTick MapTameTick)
open Assembly.Slice (StrongTick)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Fin 16}
  {a b c d f : PlatformState} {k j n l t r : Nat} {ip p ret : Addr} {o : StepObs}
  {m u : Ram} {x y : View}

def ExecMapBytes (p : Addr) : Prop :=
  ExecHeader p ∨ TableBytes p ∨ ExecCommitBytes p ∨ ExecReplyBytes p ∨ Window 0x123fe68 56 p

def ExecMapLocal (p : Addr) : Prop :=
  ExecMapBytes p ∨ Window 0x123fe58 8 p

omit [Kernel.Proofs.NetworkConfig] in
theorem ExecMapBytes.input (hp : ExecMapBytes p) : Inputs p := by
  rcases hp with h | h | h | h | h
  · exact ExecHeader.input h
  · exact h.records.input
  · exact ExecCommitBytes.input h
  · exact ExecReplyBytes.input h
  · exact .inl (by unfold Window at h; unfold Direct.Workspace; omega)

omit [Kernel.Proofs.NetworkConfig] in
theorem ExecMapLocal.input (hp : ExecMapLocal p) : Inputs p := by
  rcases hp with h | h
  · exact ExecMapBytes.input h
  · exact .inl (by unfold Window at h; unfold Direct.Workspace; omega)

omit [Kernel.Proofs.NetworkConfig] in
theorem ExecMapBytes.bounds (hp : ExecMapBytes p) :
    p.toNat < 0x62a9ec ∨ 0x123fe68 ≤ p.toNat ∧ p.toNat < 0x1240000 := by
  rcases hp with h | h | h | h | h
  · exact .inl h.low
  · have := h.records.2; omega
  · unfold ExecCommitBytes Direct.ProcRecovery.scratch Window at h; omega
  · unfold ExecReplyBytes Window at h; omega
  · unfold Window at h; omega

omit [Kernel.Proofs.NetworkConfig] in
theorem ExecMapLocal.outside (hp : ExecMapLocal p) (i : Fin 16) (hr : r < 256) :
    offMap i (stackPage r) 0x123fe48 p := by
  have cnt : ¬ Window (Direct.UserMap.countAddr i).toNat 8 p := by
    rw [count_nat]
    unfold Window
    rcases hp with (h | h | h | h | h) | h
    · simpa only [count_nat,Window] using h.count i
    · have := h.away i; omega
    · unfold ExecCommitBytes Direct.ProcRecovery.scratch Window at h; omega
    · unfold ExecReplyBytes Window at h; omega
    · unfold Window at h; omega
    · unfold Window at h; omega
  have bd : p.toNat < 0x62a9ec ∨ 0x123fe58 ≤ p.toNat ∧ p.toNat < 0x1240000 := by
    rcases hp with h | h
    · have := h.bounds; omega
    · unfold Window at h; omega
  have high := (stack_small hr).frame_lo i
  have pte := (stack_small hr).pte_lo i
  have sp : (bottom 0x123fe48).toNat = 0x123fe10 := by decide
  exact ⟨by unfold Window; omega,by unfold Window; omega,by unfold Window; omega,cnt⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem execMapStore (v : Addr) (lo : 0x123fe48 ≤ p.toNat) (hi : p.toNat + 8 ≤ 0x123fe68)
    (fr : Frame ExecMapBytes m u) : Frame ExecMapBytes m (memStore u p v) := by
  refine Frame.afterWrite _ _ _ fr (by omega) ?_
  intro q hq start stop
  have := hq.bounds
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem execMapWrite (v : Addr) (atSlot : p = 0x123fe48 ∨ p = 0x123fe60) :
    Frame ExecMapLocal m (memStore m p v) := by
  have pos : p.toNat = 0x123fe48 ∨ p.toNat = 0x123fe60 := by
    rcases atSlot with rfl | rfl <;> decide
  refine Frame.afterWrite _ _ _ (.refl _) (by omega) ?_
  intro q hq start stop
  rcases hq with h | h
  · have := h.bounds; omega
  · unfold Window at h; omega

omit [Kernel.Proofs.NetworkConfig] in
theorem execMapSaved : Inside ExecMapLocal 0x123fe58 8 := by
  refine ⟨by decide,by decide,?_⟩
  intro q lo hi
  exact .inr ⟨lo,hi⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem execStackPages (hw : valid w) (pages : StackPages i r x.ram) (hr : r < 256)
    (post : LivePage w i (stackPage r) 0x123fe48 ret x y) : StackPages i (r+1) y.ram := by
  refine ⟨hr,?_,?_⟩
  · intro j hj
    by_cases eq : j = r
    · subst j; exact post.mapped
    exact post.prior _ (stack_small (by omega)) (pages.done _ (by omega))
  · intro j lo hj
    have area := (stack_small hj).pte_area i
    refine (pages.empty j (by omega) hj).frame post.frame ?_
    intro u hu
    refine ⟨Direct.Inputs.stable hw (Direct.Inputs.tables
      (Direct.UserState.pages_area i _ (area.byte u hu))),?_⟩
    have sep := stack_far i lo hj
    have pos := (stack_small hj).pte_lo i
    have high := (stack_small hr).frame_lo i
    have sp : (bottom 0x123fe48).toNat = 0x123fe10 := by decide
    have := count_nat i
    have := area.1
    unfold Separate at sep
    unfold offMap Window
    rw [addr_sum _ _ (by omega)]
    omega

structure ExecMapState (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i : Fin 16) (j : Nat) (a : PlatformState) (m : Ram)
    (r l : Nat) (f : PlatformState) : Prop extends ExecKernelVisit w e sig b i j a l f where
  frame : Frame ExecMapBytes m f.cpu.external
  saved : memLoad f.cpu.external 0x123fe58 64 = 0x123fea8
  pages : StackPages i r f.cpu.external

theorem ExecLoaded.mapStart (v : ExecLoaded w e sig b k i j a n t d)
    (first : ExecLeafVisit w e sig b i j a t d 8 (ExecFirstCall i d.cpu.external) l f) :
    ExecMapState w e sig b i j a d.cpu.external 0 l f := by
  obtain ⟨z,call,mt⟩ := first.result
  have old : Direct.RoleLoader.MapState i 0x123fe40 0x123fea8 d.cpu.external 0 z.ram := by
    rw [call.ram]
    exact (v.stack.save exec_stack 0x123fea8).write exec_stack (j := 8) (.inl rfl) 0x201722
  have fr : Frame ExecMapBytes d.cpu.external z.ram := by
    rw [call.ram]
    exact execMapStore (p := 0x123fe48) 0x201722 (by decide) (by decide)
      (execMapStore (p := 0x123fe58) 0x123fea8 (by decide) (by decide) (.refl _))
  exact ⟨first.toExecKernelVisit,fr.trans (mt.mem.mono fun _ hp => ExecMapBytes.input hp),
    (mt.mem.load (by direct_bounds)).trans old.saved,
    old.pages.frame (mt.mem.mono fun q h => Direct.Inputs.tables (Direct.UserState.pages_area i q h))⟩

theorem ExecMapState.afterLeaf {cost : Nat} {Q : View → Prop}
    (v : ExecMapState w e sig b i j a m r t d)
    (out : ExecLeafVisit w e sig b i j a t d cost Q l f)
    (keep : ∀ {z}, Q z → Frame ExecMapLocal d.cpu.external z.ram) :
    ExecMapState w e sig b i j a m r l f := by
  obtain ⟨z,post,mt⟩ := out.result
  have fr := (keep post).trans (mt.mem.mono fun _ hp => ExecMapLocal.input hp)
  exact ⟨out.toExecKernelVisit,v.frame.trans (fr.mono fun _ hp => .inl hp),
    (fr.load execMapSaved).trans v.saved,v.pages.frame
      (out.frame.mono fun q h => .inr (.inr (.inl (Direct.UserState.pages_area i q h))))⟩

def ExecMapTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i : Fin 16) : Check := fun k c d o =>
  ExecLeafTick w e sig k c d o ∨ ∃ r, r < 256 ∧ MapPhysTick w e sig b i (stackPage r) k c d o

theorem ExecMapTick.strong (h : ExecMapTick w e sig b i k c d o) :
    StrongTick w e sig b k c d o := by
  rcases h with h | ⟨_,_,h⟩
  · exact StrongTick.avoid h.1 Direct.NetRun.DenialVisit.Widen.roles b
  · exact h.2.2.2.2.1

theorem execMapTame (h : MapPhysTick w e sig b i p k c d o) :
    MapTameTick w e sig b i p k c d o := by
  refine ⟨⟨⟨h.1.1.1,⟨h.1.1.2.1.1,?_⟩,h.1.1.2.2⟩,h.1.2⟩,h.2⟩
  intro q v mem kept
  exact h.1.1.2.1.2 q v mem (kept.imp_left fun hp => .inl (.inl hp))

theorem ExecMapState.pagePlan (v : ExecMapState w e sig b i j a m r t d)
    (cut : CommitEntry w e sig b k i ip j a) (hb : Booted pin w e b)
    (call : StackCall i 0x123fe40 r ret (view d)) (low : ret.toNat < 2^30) (hr : r < 256) :
    Resume.PlanCost e sig (ExecMapTick w e sig b i) 2108 t d (fun l f =>
      ExecMapState w e sig b i j a m (r+1) l f ∧ StackRegs i 0x123fe40 (view f) ∧
      LivePage w i (stackPage r) 0x123fe48 ret (view d) (view f)) := by
  have caller := call.caller (by decide) exec_stack low v.resources.io.data
    (v.selected.image.slots i) (v.resources.io.slots i) hr
  have plan := v.selected.mapCheckedPhys (k := t) (sig := sig) (model := b) hb.2.1
    v.resources.dma caller (v.toExecKernelVisit.available cut)
  rw [v.pages.cost hr] at plan
  apply (plan.map (Q := ExecMapTick w e sig b i) fun _ _ _ _ _ h => .inr ⟨r,hr,h⟩).weaken
  rintro l f ⟨path,_,_,_,_,_,sel,_,_,data,post⟩
  have fr : Frame ExecMapLocal d.cpu.external f.cpu.external :=
    post.frame.mono fun _ hp => ⟨Direct.Inputs.stable hb.1 (ExecMapLocal.input hp),hp.outside i hr⟩
  have steps := path.map (Q := ExecAdvance w e sig b) fun _ _ _ _ _ hit =>
    execMapAdvance (execMapTame hit) hb.1
  have visit := v.toExecKernelVisit.advance hb steps sel data
    (fr.mono fun _ h => .inl (.inl h)) (fr.mono fun _ h => .inl (.inr (.inl h)))
  exact ⟨⟨visit,v.frame.trans (fr.mono fun _ h => .inl h),
    (fr.load execMapSaved).trans v.saved,execStackPages hb.1 v.pages hr post⟩,
    ⟨post.sp,(post.regs 5 (by decide) (by decide)).trans call.bp,
      (post.regs 3 (by decide) (by decide)).trans call.bx⟩,post⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family

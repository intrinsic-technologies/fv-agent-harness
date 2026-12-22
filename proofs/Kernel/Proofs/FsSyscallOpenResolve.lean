import Kernel.Proofs.FsSyscallOpenExit
import Kernel.Proofs.FamilyFilesStatCopy
import Kernel.Proofs.FsSyscallOpenFront
import Kernel.Proofs.WordCompareOpenEnter

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun
open Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles (AllowedEntry ResolveInputs Scratch
  stack_ws scratch_store)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {h c : PlatformState} {t : Nat} {i : Fin 16}
  {rs : Direct.ProcessRun.Regs} {m : Ram} {x y z : View}

omit [Kernel.Proofs.NetworkConfig] in
theorem openSaved (ret : memLoad m 0x123ff18 64 = 0x200cae) : Open.Saved rs (openStack rs m) := by
  constructor <;> direct_readback [openStack]
  exact ret

omit [Kernel.Proofs.NetworkConfig] in
theorem OpenCall.transfer (c : OpenCall rs m x) (mt : Matches x y) : OpenCall rs m y := by
  refine ⟨mt.pc.trans c.pc,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,c.mem.trans mt.mem⟩
  all_goals rw [mt.regs]
  all_goals first
    | exact c.sp | exact c.bp | exact c.proc | exact c.path | exact c.buf
    | exact c.dir | exact c.ino | exact c.name | exact c.bx | exact c.caller | exact c.mode

omit [Kernel.Proofs.NetworkConfig] in
theorem OpenCall.outputs (c : OpenCall rs m x) : Resolve.Outputs x 0x123fe10 := by
  constructor <;> simp only [c.dir,c.ino] <;> decide

omit [Kernel.Proofs.NetworkConfig] in
theorem OpenCall.fetch (c : OpenCall rs m x) : memLoad x.ram 0x123fec8 64 = 0x203caf := by
  refine (c.mem.load (n := 64) ((stack_ws _ (by decide) (by decide)).mono
    (fun _ => Workspace.input))).trans ?_
  exact word64_at _ _ _

omit [Kernel.Proofs.NetworkConfig] in
theorem OpenCall.frame (c : OpenCall rs m x) :
    Frame (fun p => Inputs p ∧ ¬ Scratch p) m x.ram := by
  have spills : Frame (fun p => ¬ Scratch p) m (openStack rs m) := by
    unfold openStack
    exact scratch_store _ (scratch_store _ (scratch_store _ (scratch_store _ (scratch_store _
      (scratch_store _ (scratch_store _ (.refl _) (by decide) (by decide)) (by decide) (by decide))
      (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide))
      (by decide) (by decide)) (by decide) (by decide)
  exact (spills.mono fun _ hp => hp.2).trans (c.mem.mono fun _ hp => hp.1)

theorem OpenCall.resolve (handler : KernelHandler w e sig)
    (entry : AllowedEntry i (view h)) (out : OpenCall (view h).regs (view h).ram (view c))
    (inputs : ResolveInputs w e i c) (kc : KernelState c) (hm : restricted w c.cpu.external) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (Resolve.CallTickX w e sig) cost t c
      (Resolve.CallResult w e sig t c 0x123fe10 0x203caf) := by
  refine Resolve.resolvePlanX handler inputs.ready kc hm out.pc out.sp ⟨by decide,by decide⟩
    out.fetch (out.proc.trans entry.proc) ?_ inputs.layout inputs.tree inputs.back inputs.slot ?_
    ?_ out.outputs (by decide) inputs.cwd inputs.parents
  · rw [out.buf]
    exact ⟨by decide,by decide⟩
  · rw [out.name]
    exact ⟨by decide,by decide⟩
  · rw [out.name,out.buf]
    decide

structure OpenResolved (rs : Direct.ProcessRun.Regs) (m : Ram) (y : View) : Prop where
  pc : y.pc = 0x203caf
  sp : y.regs[4] = 0x123fed0
  bp : y.regs[5] = 0x123ff10
  bx : y.regs[3] = rs[2]
  caller : y.regs[14] = rs[7]
  mode : y.regs[15] = rs[1]
  saved : Open.Saved rs y.ram
  nonblocking : y.regs[0] ≠ 0x4000000000000000
  frame : Frame (fun p => Inputs p ∧ ¬ Scratch p) m y.ram
  success : y.regs[0] = 0 → (memLoad y.ram 0x123fee0 32).toNat < 256 ∧
    ((memLoad y.ram 0x123fee4 32).toNat < 256 ∨ memLoad y.ram 0x123fee4 32 = 0xffffffff)

omit [Kernel.Proofs.NetworkConfig] in
theorem saved_window (p : Addr) (hp : Window 0x123fee8 56 p) : Inputs p :=
  SlotModel.Workspace.input (.inr (.inl ⟨by unfold Window at hp; omega,by unfold Window at hp; omega⟩))

omit [Kernel.Proofs.NetworkConfig] in
theorem OpenCall.resolved (c : OpenCall rs m x) (word : memLoad m 0x123ff18 64 = 0x200cae)
    (post : Resolve.Post x 0x123fe10 0x203caf y) (mt : Matches y z) :
    OpenResolved rs m z := by
  have out (p : Addr) (lo : 0x123fed0 ≤ p.toNat) (hi : p.toNat < 0x123fee0 ∨ 0x123fee8 ≤ p.toNat) :
      Resolve.outside x 0x123fe10 p := by
    unfold Resolve.outside Resolve.scratchSafe Resolve.OutsideCopy
    rw [c.buf,c.name,c.dir,c.ino]
    unfold Window
    simp only [BitVec.reduceToNat]
    omega
  have fr : Frame (fun p => Inputs p ∧ ¬ Scratch p) m z.ram := by
    refine (c.frame.trans (post.frame.mono ?_)).trans (mt.mem.mono fun _ hp => hp.1)
    intro p hp
    unfold Resolve.outside Resolve.scratchSafe Resolve.OutsideCopy
    rw [c.buf,c.name,c.dir,c.ino]
    have outside := hp.2
    unfold Scratch Window at outside
    unfold Window
    simp only [BitVec.reduceToNat]
    omega
  have win : Frame (Window 0x123fee8 56) (openStack rs m) z.ram :=
    ((c.mem.mono fun p hp => saved_window p hp).trans (post.frame.mono fun p hp =>
      out p (by unfold Window at hp; omega) (by unfold Window at hp; omega))).trans (mt.mem.mono fun p hp => saved_window p hp)
  have dirIn : Inside Inputs 0x123fee0 4 := (stack_ws 0x123fee0 (by decide) (by decide)).mono
    (fun _ => Workspace.input) |>.sub 0 4 (by decide)
  have inoIn : Inside Inputs 0x123fee4 4 := (stack_ws 0x123fee0 (by decide) (by decide)).mono
    (fun _ => Workspace.input) |>.sub 4 4 (by decide)
  refine ⟨mt.pc.trans post.pc,by rw [mt.regs,post.sp]; rfl,by rw [mt.regs,post.bp,c.bp],
    by rw [mt.regs,post.bx,c.bx],by rw [mt.regs,post.r14,c.caller],
    by rw [mt.regs,post.r15,c.mode],(openSaved word).frame win,
    by rw [mt.regs]; exact post.nonblocking,fr,fun ok => ?_⟩
  have ok' : y.regs[0] = 0 := by rw [← ok,mt.regs]
  have s := post.success ok'
  have d := s.dir
  have n := s.ino
  rw [c.dir] at d
  rw [c.ino] at n
  rw [mt.mem.load (n := 32) dirIn,mt.mem.load (n := 32) inoIn]
  exact ⟨d,n⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen

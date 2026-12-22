import Kernel.Proofs.NicBarPayloadPass
import Kernel.Proofs.NicAdminProbeSchedule
import Kernel.Proofs.ColdGuardPagingNicPC
import Kernel.Proofs.RunServiceLink

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicBar
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Platform Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Statement Kernel.Proofs.Registry
open EntryRestore.Nic.Link (accepted bit)
open EntryRestore.Handoff (StringStep)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

structure PayloadPass (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (pc more : Addr) (op : UInt8) (h : Nat) (up : Bool)
    (i : Nat) (x : PlatformState) (j : Nat) (y : PlatformState) : Prop where
  ready : Ready w e y
  next : y.cpu.RIP = more
  regs : y.cpu.GPR = accepted op x.cpu.GPR
  word : memLoad y.cpu.external 0x123ffa4 32 = 0 ∨ memLoad y.cpu.external 0x123ffa4 32 = 1
  frame : Frame (fun a => Resume.StableByte w a ∧ ¬ Window 0x123ffa4 4 a)
    x.cpu.external y.cpu.external
  control : ControlRun h up e sig i x j y
  credits : y.nic.dev.ctrl.credits = x.nic.dev.ctrl.credits
  state : EventState (h+1) (decide (memLoad y.cpu.external 0x123ffa4 32 = 1)) y
  path : ∃ l z, NicAdmin.LoadResult w e sig pc payloadOp i x l z ∧
    AcceptedPayload w e sig (pc+5) (pc+11) more op l z j y
  source : ∀ {b start}, traceWith e sig b i = x → CoveredPrefix e sig b i →
    EventHistory (traceWith e sig b) (obsWith e sig b) start i →
    memLoad y.cpu.external 0x123ffa4 32 = 1 →
    ∃ u t, u < t ∧ i < t ∧ t < j ∧ LinkThrough (traceWith e sig b) (obsWith e sig b)
      start u h (h+1) ∧ Consumed (traceWith e sig b) t h

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {pc more : Addr}
  {op : UInt8} {b x y z : PlatformState} {i j l h : Nat} {up : Bool}

omit [Kernel.Proofs.NetworkConfig] in
private theorem bit_cases (r : Regs) : bit r = 0 ∨ bit r = 1 := by
  have low (v : BitVec 32) : v &&& 1 = 0 ∨ v &&& 1 = 1 := by bv_kernel
  exact low _

theorem PayloadInput.pass (pre : PayloadInput pc op h up x)
    (route : PayloadRoute pc more op)
    (load : NicAdmin.LoadResult w e sig pc payloadOp i x l z)
    (out : AcceptedPayload w e sig (pc+5) (pc+11) more op l z j y) :
    PayloadPass w e sig pc more op h up i x j y := by
  obtain ⟨k,a,o,rfl,pauses,mt,_,wit⟩ := load.last
  obtain ⟨atK,early⟩ := pre.pauses pauses mt
  obtain ⟨read,credit⟩ := pre.state.load load
  obtain ⟨after,paid⟩ := read.state.throughQuiet (w := w)
    (out.path.map fun _ _ _ _ _ chk => chk.1)
  refine ⟨out.ready,out.pc,?_,?_,(load.frame.mono fun _ hp => hp.1).trans out.frame,
    read.trans after,paid.trans credit,atK.advanced wit out,⟨k+1,z,load,out⟩,?_⟩
  · have eq : a.cpu.GPR = x.cpu.GPR := mt.regs
    rw [atK.registers route wit out,eq]
  · rw [out.word]
    exact bit_cases _
  · intro b start actual cov history one
    obtain ⟨covered,actualK,_⟩ := pauses.traced actual cov
    obtain ⟨u,t,before,after,lt,link,consumed⟩ := atK.source route wit out actualK covered
      (history.extend early.trace actual cov) one
    have le := pauses.fold (fun j _ => i ≤ j) (Nat.le_refl _)
      (fun _ _ _ _ prev _ _ => Nat.le_succ_of_le prev)
    exact ⟨u,t,Nat.lt_trans before after,Nat.lt_of_le_of_lt le after,lt,link,consumed⟩

theorem PayloadRoute.planString (route : PayloadRoute pc more op)
    (he : EnvValid c6iMetalLayout e) (ready : Ready w e x)
    (pre : PayloadInput pc op h up x) :
    Resume.PlanCost e sig (PC.protect (NicAdmin.ReadCheck w e sig)) 9 i x
      (fun j y => StringStep x y ∧ PayloadPass w e sig pc more op h up i x j y) := by
  obtain ⟨test,stop,d,tail⟩ := route.tail
  have no : pc ≠ KernelLinkMap.pinned.execCloexecPc := by
    rcases route.which with ⟨rfl,_⟩|⟨rfl,_⟩ <;> decide
  have read := route.issue.planPC (sig := sig) (i := i) he ready.toReady ready.dmaBacked
    pre.ip (payloadGuardAt pre.base pre.index) no
  apply (read.map (Q := PC.protect (NicAdmin.ReadCheck w e sig))
    (fun _ _ _ _ _ chk => ⟨.inr (.inr (.inl chk.1)),chk.2⟩)).bind (m := 8)
  intro l z load
  obtain ⟨k,a,o,rfl,path,mt,_,wit⟩ := load.last
  obtain ⟨next,bp,si⟩ := (pre.pauses path mt).1.after wit
  have run := acceptPayloadString (sig := sig) (i := k+1) tail he
    (NicAdmin.ready_load ready load) next bp si
  have sample := StringStep.load load (fun _ _ => rfl)
  exact (run.map (Q := PC.protect (NicAdmin.ReadCheck w e sig))
    (fun _ _ _ _ _ chk => ⟨.inl chk.1,chk.2⟩)).weaken
      (fun out => ⟨sample.trans out.1,pre.pass route load out.2⟩)

theorem PayloadPass.rx (pass : PayloadPass w e sig pc more op h up i x j y)
    (rx : RunService.BootRx e sig b i x) : RunService.BootRx e sig b j y := by
  obtain ⟨l,z,load,out⟩ := pass.path
  apply (rx.load load).quiet (w := w) (out.path.map fun _ _ _ _ _ chk => chk.1)
  apply out.frame.mono
  intro p hp
  refine ⟨Inputs.stable out.ready.cpu.world (RunService.counter_input hp),?_⟩
  unfold RunService.CounterBytes Window at hp
  unfold Window
  omega

end Kernel.Proofs.Direct.NicBar

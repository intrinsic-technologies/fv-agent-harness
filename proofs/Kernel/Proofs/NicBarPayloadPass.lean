import Kernel.Proofs.NicBarPayloadTail

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicBar
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Platform Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees
open EntryRestore.Nic.Link (Tail bit counter increment accepted «masked» firstTail secondTail)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

structure PayloadRoute (pc more : Addr) (op : UInt8) : Prop where
  issue : NicAdmin.LoadSite pc payloadOp
  tail : ∃ test stop d, Tail (pc+5) (pc+11) test more stop op d
  which : (pc = 0x209256 ∧ op = 0xc3) ∨ (pc = 0x20939e ∧ op = 0xc0)

omit [Kernel.Proofs.NetworkConfig] in
theorem firstPayload : PayloadRoute 0x209256 0x209217 0xc3 :=
  ⟨NicAdmin.ip209256,⟨_,_,_,firstTail⟩,.inl ⟨rfl,rfl⟩⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem secondPayload : PayloadRoute 0x20939e 0x20935f 0xc0 :=
  ⟨NicAdmin.ip20939e,⟨_,_,_,secondTail⟩,.inr ⟨rfl,rfl⟩⟩

structure PayloadInput (pc : Addr) (op : UInt8) (h : Nat) (up : Bool) (x : PlatformState) : Prop where
  ip : x.cpu.RIP = pc
  bp : x.cpu.GPR[5] = 0x123ffd0
  si : x.cpu.GPR[6] = 0
  count : x.cpu.GPR[counter op].toNat = h
  base : x.cpu.GPR[15] = BitVec.ofNat 64 enaAenqBase
  index : x.cpu.GPR[7].toNat = 64 * (h%16)
  state : EventState h up x
  group : ramReadU16 x.cpu.external (eventDst h) = 0
  flags : ramReadByte x.cpu.external (eventDst h + 4) = (eventPhase h).toUInt8

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {pc more : Addr}
  {op : UInt8} {b x y z a : PlatformState} {i j k h start : Nat} {up : Bool} {o : StepObs}

omit [Kernel.Proofs.NetworkConfig] in
theorem PayloadInput.used (pre : PayloadInput pc op h up x) : h < x.nic.dev.ctrl.produced := by
  apply pre.state.ring.owner.mp
  rw [pre.flags]
  change eventPhase h % 256 % 2 = eventPhase h
  unfold eventPhase
  omega

theorem PayloadInput.pauses (pre : PayloadInput pc op h up x)
    (path : Span e sig (NicAdmin.Paused w e sig) i x k a) (mt : Matches (view x) (view a)) :
    PayloadInput pc op h up a ∧ ControlRun h up e sig i x k a := by
  have run := (pre.state.throughQuiet (w := w) (path.map fun _ _ _ _ _ tick => tick.quiet)).1
  obtain ⟨flags,group⟩ := run.header pre.state pre.used
  have eq : a.cpu.GPR = x.cpu.GPR := mt.regs
  refine ⟨⟨mt.pc.trans pre.ip,?_,?_,?_,?_,?_,run.state,
    group.trans pre.group,flags.trans pre.flags⟩,run⟩
  all_goals rw [eq]
  · exact pre.bp
  · exact pre.si
  · exact pre.count
  · exact pre.base
  · exact pre.index

theorem PayloadInput.after (pre : PayloadInput pc op h up x)
    (wit : NicAdmin.LoadWitness w e sig pc payloadOp k x z o) :
    z.cpu.RIP = (pc+5 : Addr) ∧ z.cpu.GPR[5] = 0x123ffd0 ∧ z.cpu.GPR[6] = 0 := by
  obtain ⟨next,regs⟩ := payloadLoad wit pre.base pre.index
  exact ⟨next,by simp [regs,pre.bp],by simp [regs,pre.si]⟩

omit [Kernel.Proofs.NetworkConfig] in
private theorem acceptedRdx (route : PayloadRoute pc more op) (r : Regs) (val : Addr) :
    accepted op (Vector.set r 2 val) = accepted op r := by
  have ne : (counter op).val ≠ 2 := by
    rcases route.which with ⟨_,rfl⟩|⟨_,rfl⟩ <;> decide
  apply Vector.ext
  intro n hn
  by_cases eq : n = 2
  · subst n
    simp [accepted]
  by_cases six : n = 6
  · subst n
    simp [accepted]
  by_cases here : n = (counter op).val
  · subst n
    simp (disch := omega) [accepted,increment]
  simp (disch := omega) [accepted,increment]

theorem PayloadInput.registers (pre : PayloadInput pc op h up x)
    (route : PayloadRoute pc more op)
    (wit : NicAdmin.LoadWitness w e sig pc payloadOp k x z o)
    (out : AcceptedPayload w e sig (pc+5) (pc+11) more op (k+1) z j y) :
    y.cpu.GPR = accepted op x.cpu.GPR := by
  rw [out.regs,«masked»,acceptedRdx route,(payloadLoad wit pre.base pre.index).2,acceptedRdx route]

theorem PayloadInput.advanced (pre : PayloadInput pc op h up x)
    (wit : NicAdmin.LoadWitness w e sig pc payloadOp k x z o)
    (out : AcceptedPayload w e sig (pc+5) (pc+11) more op (k+1) z j y) :
    EventState (h+1) (decide (memLoad y.cpu.external 0x123ffa4 32 = 1)) y := by
  rw [out.word]
  exact (pre.state.payload wit pre.base pre.index pre.used pre.group out.path).1.state

theorem PayloadInput.source (pre : PayloadInput pc op h up x)
    (route : PayloadRoute pc more op)
    (wit : NicAdmin.LoadWitness w e sig pc payloadOp k x z o)
    (out : AcceptedPayload w e sig (pc+5) (pc+11) more op (k+1) z j y)
    (actual : traceWith e sig b k = x) (cov : CoveredPrefix e sig b k)
    (history : EventHistory (traceWith e sig b) (obsWith e sig b) start k)
    (one : memLoad y.cpu.external 0x123ffa4 32 = 1) :
    ∃ u t, u < k ∧ k < t ∧ t < j ∧ LinkThrough (traceWith e sig b) (obsWith e sig b)
      start u h (h+1) ∧ Consumed (traceWith e sig b) t h := by
  obtain ⟨l,c,le,write⟩ := out.stored
  have here : (pc = 0x209256 ∧ x.cpu.GPR[3].toNat = h) ∨
      (pc = 0x20939e ∧ x.cpu.GPR[0].toNat = h) := by
    rcases route.which with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact .inl ⟨rfl,pre.count⟩
    · exact .inr ⟨rfl,pre.count⟩
  have room := Nat.le_trans pre.state.ring.paid pre.state.ring.room
  obtain ⟨u,t,_,before,after,atL,link,consumed⟩ := payloadSource wit write actual cov
    history here pre.base pre.index pre.used room pre.group pre.flags (out.word.symm.trans one)
  exact ⟨u,t,before,after,by omega,link,consumed⟩

end Kernel.Proofs.Direct.NicBar

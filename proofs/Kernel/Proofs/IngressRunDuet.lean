import Kernel.Proofs.IngressRunCursor
import Kernel.Proofs.IngressRunParallel
import Kernel.Proofs.RunNmiFilter
import Kernel.Proofs.SlotModelHandlers

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunIngress
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Layout Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PacketFilter
open IngressFilter
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {rx : Rx}
  {b x y a z l r : PlatformState} {i rank : Nat} {c d : RxCompletion}
  {cs ds : List RxCompletion} {f g : ByteArray} {whole : Bool}
  {I : Invariant} {J : Strengthening} {pc : Addr} {ps : List Addr} {t u : BusCpu}

theorem PrivateBacked.high (h : SlotModel.HighCert.Ready w e x) :
    PrivateBacked x.cpu.external := by
  intro p hp
  rcases hp with ⟨dma,_⟩ | ⟨stack,lo⟩ | ⟨lo,hi,_⟩
  · exact h.aperture p dma
  · exact h.backed p ⟨lo,stack.2⟩
  · apply h.aperture
    change 0x1605000 ≤ p.toNat at lo
    change p.toNat < 0x1606000 at hi
    change 0x1600000 ≤ p.toNat ∧ p.toNat < 0x1a00000
    omega

inductive Duet (w : InitialWorld) (e : PlatformEnv) (rx : Rx) (sig : SignalSchedule)
    (b : PlatformState) : List Addr → Relation where
  | run {a z x y : PlatformState} {i rank : Nat} {c d : RxCompletion}
      {cs ds : List RxCompletion} {f g : ByteArray} {whole : Bool} {ps : List Addr} :
      ReadPair w a z rank c d f g whole → CpuEq a z →
      a.cpu.GPR[15] = (if whole then 1 else 0) →
      IngressFilter.Cursor (effectiveCfg pin w.deviceMac) f w e sig b a rank c cs ps i x →
      IngressFilter.Cursor (effectiveCfg pin w.deviceMac) g w (withRx e rx) sig b z rank d ds ps i y →
      (Resume.Pending x ↔ Resume.Pending y) → Duet w e rx sig b ps i x y
  | interrupted {x y l r : PlatformState} {i : Nat} {o s : StepObs} {pc : Addr} {ps : List Addr} :
      PrivateBacked x.cpu.external →
      SlotModel.KernelInterruption w e sig i x l o →
      SlotModel.KernelInterruption w (withRx e rx) sig i y r s →
      Duet w e rx sig b (pc :: ps) (i+1) l r →
      Duet w e rx sig b (pc :: ps) i x y

theorem Duet.start (pair : Pair J w e rx sig b i x y) (same : CpuEq x y)
    (read : ReadPair w x y rank c d f g whole)
    (flag : x.cpu.GPR[15] = if whole then 1 else 0)
    (left : SlotModel.HighCert.Ready w e x) (right : SlotModel.HighCert.Ready w (withRx e rx) y)
    (lx : SlotModel.KernelState x) (ry : SlotModel.KernelState y)
    (live : RunService.Reading e sig b rank c cs i x)
    (other : RunService.Reading (withRx e rx) sig b rank d ds i y)
    (ins : Installed x.cpu.external (effectiveCfg pin w.deviceMac))
    (ip : x.cpu.RIP = 0x207560) (data : x.cpu.GPR[6] = RunService.source c)
    (config : x.cpu.GPR[7] = cfgPtr) (len : x.cpu.GPR[2].toNat = f.size)
    (stack : Inside Inputs (view x).sp 8) (ret : memLoad x.cpu.external (view x).sp 64 = 0x2097bd) :
    Duet w e rx sig b (callPCs f.size) i x y := by
  obtain ⟨one,two⟩ := read.parallel (pair.matchInput same) ins left.present ip data config len stack ret
  rw [read.id] at two
  refine .run read same flag (.beginCall left lx live one) (.beginCall right ry other two) ?_
  have ev : x.cpu.Current_Event = y.cpu.Current_Event := congrArg (·.Current_Event) same
  unfold Resume.Pending
  rw [ev]

theorem Duet.finish (h : Duet w e rx sig b [] i x y) :
    x.cpu.RIP = 0x2097bd ∧ y.cpu.RIP = 0x2097bd ∧
      KeepsRegs [0] x.cpu.GPR y.cpu.GPR ∧ maskAt (view x) = maskAt (view y) ∧
      (Resume.Pending x ↔ Resume.Pending y) := by
  cases h with
  | run read same flag left right pend =>
    have lx := left.finish.result
    have ry := right.finish.result
    obtain ⟨eq,mask,_⟩ := read.exits lx ry (congrArg (·.GPR) same).symm flag
    exact ⟨lx.pc,ry.pc,eq,mask,pend⟩

end Kernel.Proofs.Direct.RunIngress

import Kernel.Proofs.RunGuardRequest

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.PageTable
open Kernel.Spec.Guarantees.Definitions
open Assembly (Here Move Stop)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

structure EnteredCall (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (ip : Addr) : Prop where
  origin : RequestAt w e sig b j (traceWith e sig b j)
  number : regRax (traceWith e sig b j).cpu = 31
  issued : SlotModel.SysTransition.IssuedCall w e sig b j 0 3 ip
  step : UserRun.Transition w e sig b j (traceWith e sig b j) 0
    (traceWith e sig b (j+1)) (obsWith e sig b j)
  log : UserRun.UserEdge w e sig b 0 j (traceWith e sig b j)
    (traceWith e sig b (j+1)) (obsWith e sig b j)
  device : FirstDevice e sig b (j+1) (traceWith e sig b (j+1))

inductive Route (later : Invariant) (w : InitialWorld) (e : PlatformEnv)
    (sig : SignalSchedule) (b : PlatformState) : Nat → PlatformState → Prop where
  | paging {k} : RunCold.Exit w e sig b k → Route later w e sig b k (traceWith e sig b k)
  | first {k x} : Assembly.Chosen FirstStop w e sig b k x → Route later w e sig b k x
  | running {k x} : RequestAt w e sig b k x → (RequestBytes x ∨ RequestNumber x) →
      Route later w e sig b k x
  | handler {k x y z o r} : RequestAt w e sig b k x → (RequestBytes x ∨ RequestNumber x) →
      traceWith e sig b k = x → RunNmi.UserRoundTrip 0 w e sig k x y z o r →
      Route later w e sig b (k+1) y
  | issued {j ip} : EnteredCall w e sig b j ip →
      Route later w e sig b (j+1) (traceWith e sig b (j+1))
  | next {k x} : later w e sig b k x → Route later w e sig b k x

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {later : Invariant}
  {b x y z : PlatformState} {k : Nat} {o r : StepObs}

theorem Route.resume (h : RequestAt w e sig b k x) (code : RequestBytes x ∨ RequestNumber x)
    (atX : traceWith e sig b k = x) (irq : RunNmi.UserRoundTrip 0 w e sig k x y z o r)
    (p : Here w e sig b (k+1) y) : Move (Route later) w e sig b (k+1) y := by
  obtain ⟨up,dev⟩ := h.device
  obtain ⟨i,a,start,path⟩ := h.prior
  apply irq.moveLaunch p h.user atX up dev
  intro user d span
  exact .running ⟨user,⟨up,d⟩,⟨i,a,start,path.trans span⟩,irq.single,irq.tf.trans h.tf⟩
    (h.resumeCode irq code)

theorem Route.request (p : Here w e sig b k x) (h : RequestAt w e sig b k x)
    (code : RequestBytes x ∨ RequestNumber x) : Move (Route later) w e sig b k x := by
  have pause : ∀ y z o r, RunNmi.UserRoundTrip 0 w e sig k x y z o r →
      Route later w e sig b (k+1) y := fun _ _ _ _ irq => .handler h code p.atIndex irq
  rcases code with ⟨a0,a1,a2,a3,a4,a5,a6⟩ | ⟨nr,b0,b1⟩
  · apply h.user.pidMove p h.device.init h.single h.tf a0 a1 a2 a3 a4 pause
    intro y o tr log user pc ax single tf bytes
    refine .running (h.loaded p tr log user single tf) (.inr ⟨ax,?_,?_⟩)
    · rw [pc]
      exact (bytes _ _).mpr a5
    · rw [pc,show x.cpu.RIP + 5 + 1 = x.cpu.RIP + 6 from BitVec.add_assoc x.cpu.RIP 5 1]
      exact (bytes _ _).mpr a6
  · have atX := p.atIndex
    subst x
    apply h.user.syscallMove p h.single b0 b1 pause
    intro y o tr log issued
    exact .issued ⟨h,nr,issued,tr,log,h.device.after p h.user.cpu tr log⟩

theorem Route.driver
    (boot : ∀ {w e b}, Booted pin w e b → ∀ sig, Assembly.Startup FirstStop w e sig b)
    (other : ∀ {w e sig b k x}, Here w e sig b k x →
      Assembly.Chosen FirstStop w e sig b k x → ¬ RequestBytes x →
      Move (Route later) w e sig b k x)
    (call : ∀ {w e sig b j ip}, Here w e sig b (j+1) (traceWith e sig b (j+1)) →
      EnteredCall w e sig b j ip → Move (Route later) w e sig b (j+1) (traceWith e sig b (j+1)))
    (rest : ∀ {w e sig b k x}, Here w e sig b k x → later w e sig b k x →
      Stop w e sig b k x → Move (Route later) w e sig b k x) :
    Assembly.Driver (Route later) := by
  refine ⟨fun _ pg => .paging pg,?_⟩
  intro w e sig b k x p s cut
  cases s with
  | paging pg =>
    have plan : Assembly.Startup (Route later) w e sig b :=
      (boot p.boot sig).weaken fun u => ⟨u.1,.first u⟩
    exact plan.move p pg
  | first out =>
    by_cases code : RequestBytes x
    · exact Route.request p (.start out) (.inl code)
    · exact other p out code
  | running h code => exact Route.request p h code
  | handler h code atX irq => exact Route.resume h code atX irq p
  | issued h => exact call p h
  | next h => exact rest p h cut

end Kernel.Proofs.Direct.RunGuardCold

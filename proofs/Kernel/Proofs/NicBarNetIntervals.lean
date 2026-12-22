import Kernel.Proofs.NicBarNetScheduled

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Checked.Execution Kernel.Spec.PageTable
open Assembly.Slice (Program Request ReturnedAt callerPC)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

structure TransportIntervals (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) : Prop where
  early : ∀ n, CoveredPrefix e sig b n →
    Span e sig (Assembly.Tick w e sig b) 0 b (n+1) (traceWith e sig b (n+1)) →
    Obligation w e sig b n
  initial : ∀ i, Kernel.Proofs.Checked.FirstUser (traceWith e sig b) i →
    Uncharged e sig b i (traceWith e sig b i)
  other : ∀ i n, i ≤ n → CoveredPrefix e sig b n → Kernel.Proofs.Checked.FirstUser (traceWith e sig b) i →
    Uncharged e sig b i (traceWith e sig b i) → Registry.Launch (traceWith e sig b) i →
    Assembly.User w e sig b i (traceWith e sig b i) 0 →
    ¬ Program (traceWith e sig b i) → Obligation w e sig b n
  peer : ∀ {i j m l n up entry sp}, l ≤ n → CoveredPrefix e sig b n →
    Kernel.Proofs.Checked.FirstUser (traceWith e sig b) i → Program (traceWith e sig b i) →
    Registry.Launch (traceWith e sig b) i →
    Request w e sig b up i (traceWith e sig b i) m j →
    ReturnedAt w e sig b up j (callerPC (traceWith e sig b i)) entry sp l (traceWith e sig b l) →
    Uncharged e sig b l (traceWith e sig b l) →
    Assembly.Here w e sig b l (traceWith e sig b l) →
    Assembly.Slice.LaterUser w e sig b l (traceWith e sig b l) 1 →
    FxState.ValidSlot (traceWith e sig b l).cpu.external 0 → Obligation w e sig b n

theorem TransportIntervals.atTick {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {n : Nat}
    (rest : TransportIntervals w e sig b) (hb : Booted pin w e b)
    (cov : CoveredPrefix e sig b n) : Obligation w e sig b n := by
  rcases Assembly.Slice.bootToGetpid hb sig n with
    ⟨_,path⟩ | ⟨i,lo,first,choice,_,up,ip,rsp,entry,sp,launch,select⟩
  · exact rest.early n cov path
  have h := rest.initial i first
  by_cases code : Program (traceWith e sig b i)
  · rcases select code with ⟨tr,_,_⟩ | ⟨m,j,_,req,_,_,l,jl,hi,_,path,last⟩
    · have done := h.beforePeer (l := n+1) hb first code (by omega) tr.history
        (fun _ low high => by omega)
      exact done.2.2 n lo (Nat.lt_succ_self _)
    · have steps := (path.traced (b₀ := b) rfl req.call.issued.covered).2.2
      have ij := req.call.le
      obtain ⟨post,reg,ticks⟩ := h.beforePeer (l := l) hb first code (by omega)
        req.call.trace.history (fun t low high => (steps t low high).kernel)
      rcases Nat.lt_or_ge n l with unfinished | returned
      · exact ticks n lo unfinished
      · rcases last with eq | out
        · omega
        · obtain ⟨_,_,_,_,fx,here,user,_⟩ := out.reentered first req.call
          exact rest.peer returned cov first code reg req out post here user fx
  · exact rest.other i n lo cov first h launch.out.launch choice.1 code

theorem transportOfIntervals
    (rest : ∀ {w e sig b}, Booted pin w e b → TransportIntervals w e sig b) :
    Kernel.Proofs.Checked.selectedNetworkTransportIsolation := by
  intro sig
  refine ⟨rfl,?_⟩
  intro w e b hb
  obtain ⟨frames,bytes⟩ := initial_counts hb
  exact ⟨frames,bytes,fun _ cov => (rest (sig := sig) hb).atTick hb cov⟩

end Kernel.Proofs.Direct.NetRun

import Harness.Proofs.ServiceWallTimeTrace
import Harness.Proofs.ServiceWallTimeLinked
import Harness.Proofs.ProcessServiceCallsHelper
import Harness.Proofs.ProcessServiceCallsAdvance
import Harness.Proofs.ProcessTlsEntrySpEdges

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open _root_.Harness.Spec.Headline (mbedCode)
open _root_.Harness.Proofs.ServiceObservable (TlsHelperPC)
open _root_.Harness.Proofs.ProcessScrub (Regular AtCall ProtectedThrough HelperStep HelperCut)
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceTrace (During Through)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state

namespace WallTime
variable {r : KernelRun} {k i t j l top : Nat} {a : Slot.CPU} {P B : Nat → Prop}

private theorem destinations (num : gpr a 0 = 32) (high : Secure.globalEnd ≤ (gpr a 6).toNat)
    (w₁ : DataWritable a (gpr a 6) 8) (w₂ : DataWritable a (gpr a 6 + 8) 8) :
    ServiceTrace.Destinations a := by
  have area := span w₁ w₂
  change 0x103ef1000 ≤ (gpr a 6).toNat at high
  refine ⟨?_,fun _ => ⟨area,⟨Nat.le_of_lt (Window.no_wrap area (by decide)),.inr ?_,.inr high⟩,
    by omega,.inr (by omega)⟩,?_⟩
  · intro bad
    exact ((by decide : (32 : Word) ≠ 0) (num.symm.trans bad)).elim
  · change 0x100de7db0 ≤ _
    omega
  · intro bad
    rw [num] at bad
    exact ((by decide : ¬ ((32 : Word) = 33 ∨ (32 : Word) = 35)) bad).elim

private theorem heap (here : Boundary r j a) (num : gpr a 0 = 32)
    (high : Secure.globalEnd ≤ (gpr a 6).toNat) : LibFields.HeapIssue r j := by
  apply LibFields.HeapIssue.outside here
  have nr : Kernel.Spec.Machine.gpr a 0 = 32 := num
  have lower : 0x100160390 ≤ (Kernel.Spec.Machine.gpr a 6).toNat :=
    Nat.le_trans (by decide : 0x100160390 ≤ Secure.globalEnd) high
  refine ⟨fun _ => Or.inr lower,fun _ => Or.inr lower,?_⟩
  rintro (random | recv)
  · exact ((show (32 : Word) ≠ 33 by decide) (nr.symm.trans random)).elim
  · exact ((show (32 : Word) ≠ 35 by decide) (nr.symm.trans recv)).elim

private theorem clockThrough (observe : ServiceTrace.Dispatch) (run : ServiceTrace.Run r k t)
    (lo : k ≤ i) (hi : i ≤ t) (start : Boundary r i a) (pos : Http.Cpu.At a 0x12a6)
    (num : gpr a 0 = 32) (high : Secure.globalEnd ≤ (gpr a 6).toNat)
    (w₁ : DataWritable a (gpr a 6) 8) (w₂ : DataWritable a (gpr a 6 + 8) 8) :
    Through (HelperStep r k t) (HelperCut r) i t fun l =>
      i < l ∧ ∃ b value, Boundary r l b ∧ (physicalEnv r k t).syscall a b ∧
        Secure.Wall.Response a b value := by
  have obs := observe run.horizon run.view run.dispatch (codeAt pos Ops.pinned12a6) lo hi start
  have allowed : (gpr a 0).toNat ∈ [32,33,34,35] := by rw [num]; decide
  have pc : TlsHelperPC a.RIP := by rw [pos.ip]; unfold TlsHelperPC; decide
  have low : a.RIP.toNat < 0x100004c6e := by rw [pos.ip]; decide
  rcases obs.helper (k := k) (destinations num high w₁ w₂) allowed pc
      (fun _ _ _ here => heap here num high) low with
      done | ⟨l,il,lt,steps,j,ij,jl,here,entry,ret,_⟩
  · exact .inl done
  · exact .inr ⟨l,il,lt,steps,Nat.lt_of_le_of_lt ij jl,
      replyAt run.view (Nat.le_trans lo ij) here entry ret lt pos num w₁ w₂⟩

def Destination (r : KernelRun) (pc : Word) : Prop :=
  ∀ {j : Nat} {u : Slot.CPU}, Boundary r (j+1) u → u.RIP = pc → TlsEntrySp.Observation r j

structure Trace (r : KernelRun) (k t : Nat) (P B : Nat → Prop) : Prop where
  step : ∀ {j}, HelperStep r k t j → P j
  finish : ∀ {j}, HelperCut r j → B j
  walk : ∀ {i s u}, ProtectedWalk s u → s.RIP ≠ pcAt 0x1a82 →
    k ≤ i → i ≤ t → Boundary r i s →
    (∀ {j}, Boundary r (j+1) u → TlsEntrySp.Observation r j) →
    Through P B i t fun l => Boundary r l u

private structure Visit (r : KernelRun) (P : Nat → Prop) (i t j : Nat) (s : Slot.CPU) : Prop where
  lo : i ≤ j
  hi : j ≤ t
  here : Boundary r j s
  prior : During P i j

private def traceDriver (trace : Trace r k t P B) (observe : ServiceTrace.Dispatch)
    (run : ServiceTrace.Run r k t) (start : k ≤ i) : Driver r k t where
  link := Visit r P i t
  stop := During P i t ∧ B t
  span _ _ := True
  join _ _ := True.intro
  protect := True
  permitted := Destination r
  low off mem := by
    intro j u b ip _ _ _ app
    refine TlsEntrySp.Observation.offset b ip ?_ app
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    omega
  walk h _ safe source dest := by
    rcases trace.walk (safe True.intro) source (Nat.le_trans start h.lo) h.hi h.here
        (fun {_} b {_ _ _} app => dest b rfl app) with ⟨endAt,quiet⟩ | ⟨m,le,hi,more,after⟩
    · exact .inl ⟨h.prior.join endAt,quiet⟩
    · exact .inr ⟨m,le,⟨Nat.le_trans h.lo le,hi,after,h.prior.join more⟩,True.intro⟩
  clock h pos num high w₁ w₂ := by
    rcases clockThrough observe run (Nat.le_trans start h.lo) h.hi h.here pos num high w₁ w₂ with
        ⟨endAt,quiet⟩ | ⟨m,le,hi,more,lt,b,value,after,edge,resp⟩
    · exact .inl ⟨h.prior.join (fun j lo hi => trace.step (endAt j lo hi)),trace.finish quiet⟩
    · exact .inr ⟨m,b,value,lt,⟨Nat.le_trans h.lo le,hi,after,
        h.prior.join (fun j lo hi => trace.step (more j lo hi))⟩,edge,resp,True.intro⟩

theorem through (trace : Trace r k t P B) (observe : ServiceTrace.Dispatch)
    (run : ServiceTrace.Run r k t) (lo : k ≤ i) (hi : i ≤ t) (start : Boundary r i a)
    (args : WallTimeCall a top) (null : gpr a 7 = 0) (dest : Destination r (stackTop a)) :
    Through P B i t fun l => ∃ u value,
      Boundary r l u ∧ Secure.Wall.Result (physicalEnv r k t) a u value ∧ SameTransport a u ∧
      Secure.Delta a u top ∧ Secure.SameFlags a u ∧ (mbedCode (stackTop a) → mbedCode u.RIP) := by
  have initial : Visit r P i t i a := ⟨Nat.le_refl _,hi,start,During.empty⟩
  rcases WallTime.run (n := i) (traceDriver trace observe run lo) initial args dest (fun _ => null)
      with done | ⟨l,u,value,_,link,_,result⟩
  · exact .inl done
  · have visit : Visit r P i t l u := link
    exact .inr ⟨l,visit.lo,visit.hi,visit.prior,u,value,visit.here,result⟩

end WallTime

theorem wallTimeThrough (walks : ProtectedThrough) (observe : ServiceTrace.Dispatch) :
    WallTimeThrough := by
  intro r k i t s run lo hi start point ra null _
  have args := WallTimeCall.ofNull point (.inr ra) (Nat.le_refl _) null
  have trace : WallTime.Trace r k t (Regular r k t) (fun j => ¬ AtCall r j) :=
    ⟨fun h => h.1,fun h => h.1,fun path _ => walks run.horizon run.view run.forms path⟩
  have dest : WallTime.Destination r (stackTop s) := by
    intro j u b ip _ _ _ app
    exact TlsEntrySp.Observation.offset b (ip.trans ra) (by decide) app
  rcases WallTime.through trace observe run lo hi start args null dest with
      done | ⟨l,il,lt,steps,u,value,here,result,same,_⟩
  · exact .inl done
  · exact .inr ⟨l,il,lt,steps,u,value,here,result,same⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport

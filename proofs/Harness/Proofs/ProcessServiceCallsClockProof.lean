import Harness.Proofs.ProcessServiceCallsHelperClock
import Harness.Proofs.ProcessServiceCallsHelper
import Harness.Proofs.ProcessServiceCallsDispatch

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.ServiceTrace
open JobChannel.Gate JobChannel.Startup JobChannel.CoreTransfer
open X86Proofs
open _root_.Harness.Spec.Headline (serviceUser)
open _root_.Harness.Spec.ServiceSecurity (slotCpu)
open _root_.Harness.Proofs.ServiceObservable (TlsHelperPC)
open _root_.Harness.Proofs.ProcessScrub (Regular AtCall HelperStep HelperCut)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {i k t ra : Nat} {s u a : Slot.CPU}

theorem clockBuffer (call : ClockCall s u a ra)
    (room : Launch.Machine.srcEnd + 48 ≤ (stackPtr s).toNat) :
    Launch.Machine.srcEnd ≤ (gpr a 6).toNat ∧ (gpr a 6).toNat + 16 ≤ (stackPtr s).toNat := by
  have size := call.request.size
  have depth := call.depth
  have lim := (stackPtr s).isLt
  have off : (gpr a 6).toNat = (stackPtr a).toNat + 16 := by
    rw [call.request.buf,BitVec.add_assoc,BitVec.toNat_add_of_lt] <;>
      simp only [show (8 : BitVec 64) + 8 = 16 by decide,
        show (16 : BitVec 64).toNat = 16 by rfl] <;> omega
  omega

theorem clockDestinations (call : ClockCall s u a ra)
    (room : Launch.Machine.srcEnd + 48 ≤ (stackPtr s).toNat) : Destinations a := by
  obtain ⟨low,high⟩ := clockBuffer call room
  have lim := (stackPtr s).isLt
  have bound : (gpr a 6).toNat + 16 ≤ 2^64 := by omega
  change 0x103ef1000 ≤ (gpr a 6).toNat at low
  refine ⟨?_,fun _ => ⟨clockOutputSpan call,⟨bound,.inr ?_,.inr low⟩,?_,.inr ?_⟩,?_⟩
  · intro bad
    rw [call.request.syscall] at bad
    exact ((show (32 : BitVec 64) ≠ 0 by decide) bad).elim
  · change 0x100de7db0 ≤ _
    omega
  · omega
  · omega
  · intro bad
    rw [call.request.syscall] at bad
    exact ((show ¬ ((32 : BitVec 64) = 33 ∨ (32 : BitVec 64) = 35) by decide) bad).elim

theorem clockHeap (call : ClockCall s u a ra)
    (room : Launch.Machine.srcEnd + 48 ≤ (stackPtr s).toNat)
    {j : Nat} (here : Boundary r j a) : LibFields.HeapIssue r j := by
  apply LibFields.HeapIssue.outside here
  have num : Kernel.Spec.Machine.gpr a 0 = 32 := call.request.syscall
  have high : 0x100160390 ≤ (Kernel.Spec.Machine.gpr a 6).toNat :=
    Nat.le_trans (by decide : 0x100160390 ≤ Launch.Machine.srcEnd) (clockBuffer call room).1
  refine ⟨?_,fun _ => Or.inr high,?_⟩
  · intro read
    exact ((show (32 : BitVec 64) ≠ 0 by decide) (num.symm.trans read)).elim
  · rintro (random | recv)
    · exact ((show (32 : BitVec 64) ≠ 33 by decide) (num.symm.trans random)).elim
    · exact ((show (32 : BitVec 64) ≠ 35 by decide) (num.symm.trans recv)).elim

private theorem clockSegment (run : Run r k t) (call : ClockCall s u a ra)
    (room : Launch.Machine.srcEnd + 48 ≤ (stackPtr s).toNat)
    (lo : k ≤ i) (hi : i ≤ t) (start : Boundary r i a) :
    Through (HelperStep r k t) (HelperCut r) i t fun l =>
      i < l ∧ ∃ b v, Boundary r l b ∧ (physicalEnv r k t).syscall a b ∧
        Clock.Response a b v ∧
        ∀ j, i ≤ j → j < l → serviceUser r j = true → (slotCpu r j).RIP = pcAt 0x279 := by
  have obs := clockObserved run.horizon run.view run.dispatch call lo hi start
  have num : (gpr a 0).toNat ∈ [32,33,34,35] := by rw [call.request.syscall]; decide
  have pc : TlsHelperPC a.RIP := by
    rw [call.request.pos.ip]
    unfold TlsHelperPC
    decide
  have low : a.RIP.toNat < 0x100004c6e := by
    rw [call.request.pos.ip]
    decide
  rcases obs.helperSources (k := k) (clockDestinations call room) num pc
      (fun _ _ _ here => clockHeap call room here) low with
    done | ⟨l,il,lt,steps,j,ij,jl,_,_,_,⟨b,v,after,system,response⟩,sources⟩
  · exact .inl done
  · exact .inr ⟨l,il,lt,steps,Nat.lt_of_le_of_lt ij jl,b,v,after,system,response,
      fun m im ml user => (sources m im ml user).trans call.request.pos.ip⟩

theorem helperClockSite [zone : SiteScope] (run : Run r k t)
    (call : CertClockCall (zone := zone) s u a ra)
    (room : Launch.Machine.srcEnd + 48 ≤ (stackPtr s).toNat)
    (lo : k ≤ i) (hi : i ≤ t) (start : Boundary r i a) :
    Through (HelperStep r k t) (HelperCut r) i t fun l =>
      i < l ∧ ∃ b v, Boundary r l b ∧ (physicalEnv r k t).syscall a b ∧
        Clock.Response a b v ∧
        ∀ j, i ≤ j → j < l → serviceUser r j = true → (slotCpu r j).RIP = pcAt 0x279 :=
  clockSegment run call.toClockCall room lo hi start

theorem helperClockThrough : HelperClockThrough := by
  intro r k t i ra s u a run call room lo hi start
  rcases helperClockSite run call room lo hi start with
    cut | ⟨l,il,lt,steps,later,b,v,after,system,response,_⟩
  · exact .inl cut
  · exact .inr ⟨l,il,lt,steps,later,b,v,after,system,response⟩

theorem clockAtSite (run : Run r k t) (call : ClockCall s u a ra)
    (room : Launch.Machine.srcEnd + 48 ≤ (stackPtr s).toNat)
    (lo : k ≤ i) (hi : i ≤ t) (start : Boundary r i a) :
    Through (Regular r k t) (fun j => ¬ AtCall r j) i t fun l =>
      i < l ∧ ∃ b v, Boundary r l b ∧ (physicalEnv r k t).syscall a b ∧
        Clock.Response a b v ∧
        ∀ j, i ≤ j → j < l → serviceUser r j = true → (slotCpu r j).RIP = pcAt 0x279 := by
  rcases clockSegment run call room lo hi start with ⟨steps,cut⟩ | ⟨l,il,lt,steps,last⟩
  · exact .inl ⟨fun j x y => (steps j x y).1,cut.1⟩
  · exact .inr ⟨l,il,lt,fun j x y => (steps j x y).1,last⟩

theorem clockAtLow (run : Run r k t) (call : ClockCall s u a ra)
    (room : Launch.Machine.srcEnd + 48 ≤ (stackPtr s).toNat)
    (lo : k ≤ i) (hi : i ≤ t) (start : Boundary r i a) :
    Through (Regular r k t) (fun j => ¬ AtCall r j) i t fun l =>
      i < l ∧ ∃ b v, Boundary r l b ∧ (physicalEnv r k t).syscall a b ∧
        Clock.Response a b v ∧
        ∀ j, i ≤ j → j < l → serviceUser r j = true → (slotCpu r j).RIP.toNat < 0x100004c6e := by
  rcases clockAtSite run call room lo hi start with
    cut | ⟨l,il,lt,steps,later,b,v,after,system,response,site⟩
  · exact .inl cut
  refine .inr ⟨l,il,lt,steps,later,b,v,after,system,response,?_⟩
  intro j ij jl user
  rw [site j ij jl user]
  decide

theorem clockAt : ClockAt := by
  intro r k t i ra s u a run call room lo hi start
  rcases clockAtLow run call room lo hi start with
    cut | ⟨l,il,lt,steps,later,b,v,after,system,response,_⟩
  · exact .inl cut
  · exact .inr ⟨l,il,lt,steps,later,b,v,after,system,response⟩

theorem clockThrough : ClockThrough := by
  intro r k t i ra s u a run call
  exact clockAt run call.toClockCall

end JobChannel.HTTPS.Agent.ServiceElf.Transport.ServiceTrace

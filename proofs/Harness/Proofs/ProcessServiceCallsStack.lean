import Harness.Proofs.ProcessServiceCallsClockProof
import Harness.Proofs.LibFootAbove

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.ServiceTrace
open JobChannel.Gate JobChannel.Startup JobChannel.CoreTransfer X86Proofs
open Kernel.Spec.Guarantees.ProcessView
open _root_.Harness.Spec.Headline (serviceUser)
open _root_.Harness.Spec.ServiceSecurity (slotCpu)
open _root_.Harness.Proofs.ServiceObservable (serviceUser_iff TlsHelperPC)
open _root_.Harness.Proofs.ProcessScrub (HelperStep HelperCut)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state

variable {r : KernelRun} {i j k l t top ra : Nat} {s u a : Slot.CPU} {Q : Nat → Nat → Prop}

private theorem pairThrough {P B S D F : Nat → Prop}
    (p : Through P B i t F) (s : Through S D i t F) :
    Through (fun j => P j ∧ S j) (fun j => B j ∧ D j) i t F := by
  rcases p with ⟨ps,pc⟩ | ⟨l,il,lt,ps,pl⟩ <;>
    rcases s with ⟨ss,sc⟩ | ⟨m,im,mt,ss,sm⟩
  · exact .inl ⟨fun j lo hi => ⟨ps j lo hi,ss j lo hi⟩,pc,sc⟩
  · exact .inr ⟨m,im,mt,fun j lo hi => ⟨ps j lo (Nat.lt_of_lt_of_le hi mt),ss j lo hi⟩,sm⟩
  · exact .inr ⟨l,il,lt,fun j lo hi => ⟨ps j lo hi,ss j lo (Nat.lt_of_lt_of_le hi lt)⟩,pl⟩
  · rcases Nat.le_total l m with lm | ml
    · exact .inr ⟨l,il,lt,fun j lo hi => ⟨ps j lo hi,ss j lo (Nat.lt_of_lt_of_le hi lm)⟩,pl⟩
    · exact .inr ⟨m,im,mt,fun j lo hi => ⟨ps j lo (Nat.lt_of_lt_of_le hi ml),ss j lo hi⟩,sm⟩

private def Attempt (r : KernelRun) (a : Slot.CPU) (m : Nat) : Prop :=
  User r.state m 0 → Boundary r m a ∧ ¬ User r.state (m+1) 0

private theorem retryAttempt (retry : Retry r a j) : Attempt r a j :=
  fun user => ⟨(retry user).1,(retry user).2.2.1⟩

private theorem attempts (h : Observed r i t a Q) :
    Through (Attempt r a) (fun m => User r.state m 0 → Boundary r m a) i t fun l =>
      ∃ j, i ≤ j ∧ j < l ∧ Boundary r j a ∧ Entered r j t a ∧ Resumed r j l ∧ Q j l := by
  rcases h with ⟨tries,last⟩ | ⟨j,ij,_,tries,jt,here,entry,result⟩
  · exact .inl ⟨fun m lo hi => retryAttempt (tries m lo hi),last⟩
  have cover {l : Nat} (away : Away r.state 0 j l) : During (Attempt r a) i l := by
    intro m im ml user
    rcases Nat.lt_trichotomy m j with early | rfl | late
    · exact retryAttempt (tries m im early) user
    · refine ⟨here,?_⟩
      intro next
      have cpl := next.1
      rw [entry.call.2.2.1] at cpl
      contradiction
    · exact (away m late ml user).elim
  rcases result with away | ⟨l,lt,back,extra⟩
  · exact .inl ⟨fun m lo hi => cover away m lo (by omega),
      fun user => (away t jt (Nat.lt_succ_self _) user).elim⟩
  · have jl := back.next.order
    exact .inr ⟨l,by omega,lt,cover back.next.away,j,ij,jl,here,entry,back,extra⟩

theorem transmitOutput (num : gpr a 0 = 34) :
    LibFields.Destination a (fun q n => 0 < n → q.toNat + n ≤ top) := by
  have number : Kernel.Spec.Machine.gpr a 0 = 34 := num
  refine ⟨?_,?_,?_⟩
  · intro read
    exact ((show (34 : BitVec 64) ≠ 0 by decide) (number.symm.trans read)).elim
  · intro clock
    exact ((show (34 : BitVec 64) ≠ 32 by decide) (number.symm.trans clock)).elim
  · rintro (random | recv)
    · exact ((show (34 : BitVec 64) ≠ 33 by decide) (number.symm.trans random)).elim
    · exact ((show (34 : BitVec 64) ≠ 35 by decide) (number.symm.trans recv)).elim

theorem clockStackOutput (call : ClockCall s u a ra)
    (room : Launch.Machine.srcEnd + 48 ≤ (stackPtr s).toNat) :
    LibFields.Destination a (fun q n => 0 < n → q.toNat + n ≤ (stackPtr s).toNat) := by
  have num : Kernel.Spec.Machine.gpr a 0 = 32 := call.request.syscall
  refine ⟨?_,fun _ _ => (clockBuffer call room).2,?_⟩
  · intro read
    exact ((show (32 : BitVec 64) ≠ 0 by decide) (num.symm.trans read)).elim
  · rintro (random | recv)
    · exact ((show (32 : BitVec 64) ≠ 33 by decide) (num.symm.trans random)).elim
    · exact ((show (32 : BitVec 64) ≠ 35 by decide) (num.symm.trans recv)).elim

private theorem aboveAttempts (h : During (Attempt r a) i l)
    (output : LibFields.Destination a (fun q n => 0 < n → q.toNat + n ≤ top)) :
    LibFoot.Above r i l top := by
  intro j ij jl user
  obtain ⟨pre,away⟩ := h j ij jl (serviceUser_iff.mp user)
  refine ⟨fun next => (away (serviceUser_iff.mp next)).elim,?_⟩
  intro _
  have h0 : Kernel.Spec.Machine.gpr (slotCpu r j) 0 = Kernel.Spec.Machine.gpr a 0 := pre.liftGpr 0
  have h2 : Kernel.Spec.Machine.gpr (slotCpu r j) 2 = Kernel.Spec.Machine.gpr a 2 := pre.liftGpr 2
  have h6 : Kernel.Spec.Machine.gpr (slotCpu r j) 6 = Kernel.Spec.Machine.gpr a 6 := pre.liftGpr 6
  have h7 : Kernel.Spec.Machine.gpr (slotCpu r j) 7 = Kernel.Spec.Machine.gpr a 7 := pre.liftGpr 7
  unfold LibFields.Destination
  rw [h0,h2,h6,h7]
  exact output

theorem Observed.helperStackAtCutWithRetries (h : Observed r i t a Q) (dst : Destinations a)
    (num : (gpr a 0).toNat ∈ [32,33,34,35]) (pc : TlsHelperPC a.RIP)
    (heap : ∀ j, i ≤ j → j < t → Boundary r j a → During (Retry r a) i j → LibFields.HeapIssue r j)
    (low : a.RIP.toNat < 0x100004c6e)
    (output : LibFields.Destination a (fun q n => 0 < n → q.toNat + n ≤ top)) :
    Through (HelperStep r k t) (fun m => HelperCut r m ∧ LibFoot.Above r i m top) i t fun l =>
      ∃ j, i ≤ j ∧ j < l ∧ Boundary r j a ∧ Entered r j t a ∧ Resumed r j l ∧ Q j l ∧
        (∀ m, i ≤ m → m < l → serviceUser r m = true → (slotCpu r m).RIP = a.RIP) ∧
        LibFoot.Above r i l top := by
  rcases pairThrough (h.helperWithRetries (k := k) dst num pc heap low) (attempts h) with
    ⟨steps,cut,_⟩ | ⟨l,il,lt,steps,j,ij,jl,here,entry,back,result⟩
  · have path : During (Attempt r a) i t := fun m x y => (steps m x y).2
    exact .inl ⟨fun m x y => (steps m x y).1,cut,aboveAttempts path output⟩
  · have path : During (Attempt r a) i l := fun m x y => (steps m x y).2
    exact .inr ⟨l,il,lt,fun m x y => (steps m x y).1,j,ij,jl,here,entry,back,result,
      fun m x y user => (path m x y (serviceUser_iff.mp user)).1.projection.rip,
      aboveAttempts path output⟩

theorem Observed.helperStackAtCut (h : Observed r i t a Q) (dst : Destinations a)
    (num : (gpr a 0).toNat ∈ [32,33,34,35]) (pc : TlsHelperPC a.RIP)
    (heap : ∀ j, i ≤ j → j < t → Boundary r j a → LibFields.HeapIssue r j)
    (low : a.RIP.toNat < 0x100004c6e)
    (output : LibFields.Destination a (fun q n => 0 < n → q.toNat + n ≤ top)) :
    Through (HelperStep r k t) (fun m => HelperCut r m ∧ LibFoot.Above r i m top) i t fun l =>
      ∃ j, i ≤ j ∧ j < l ∧ Boundary r j a ∧ Entered r j t a ∧ Resumed r j l ∧ Q j l ∧
        (∀ m, i ≤ m → m < l → serviceUser r m = true → (slotCpu r m).RIP = a.RIP) ∧
        LibFoot.Above r i l top :=
  h.helperStackAtCutWithRetries (k := k) (top := top) dst num pc
    (fun j ij jt here _ => heap j ij jt here) low output

theorem Observed.helperStack (h : Observed r i t a Q) (dst : Destinations a)
    (num : (gpr a 0).toNat ∈ [32,33,34,35]) (pc : TlsHelperPC a.RIP)
    (heap : ∀ j, i ≤ j → j < t → Boundary r j a → LibFields.HeapIssue r j)
    (low : a.RIP.toNat < 0x100004c6e)
    (output : LibFields.Destination a (fun q n => 0 < n → q.toNat + n ≤ top)) :
    Through (HelperStep r k t) (HelperCut r) i t fun l =>
      ∃ j, i ≤ j ∧ j < l ∧ Boundary r j a ∧ Entered r j t a ∧ Resumed r j l ∧ Q j l ∧
        (∀ m, i ≤ m → m < l → serviceUser r m = true → (slotCpu r m).RIP = a.RIP) ∧
        LibFoot.Above r i l top :=
  (h.helperStackAtCut (top := top) (k := k) dst num pc heap low output).imp_left
    (fun cut => ⟨cut.1,cut.2.1⟩)

theorem helperClockStackAtCut [zone : SiteScope] (run : Run r k t)
    (call : CertClockCall (zone := zone) s u a ra)
    (room : Launch.Machine.srcEnd + 48 ≤ (stackPtr s).toNat)
    (lo : k ≤ i) (hi : i ≤ t) (start : Boundary r i a) :
    Through (HelperStep r k t)
      (fun m => HelperCut r m ∧ LibFoot.Above r i m (stackPtr s).toNat) i t fun l =>
      i < l ∧ ∃ b v, Boundary r l b ∧ (physicalEnv r k t).syscall a b ∧
        Clock.Response a b v ∧
        (∀ j, i ≤ j → j < l → serviceUser r j = true → (slotCpu r j).RIP = pcAt 0x279) ∧
        LibFoot.Above r i l (stackPtr s).toNat := by
  have clock := call.toClockCall
  have obs := clockObserved run.horizon run.view run.dispatch clock lo hi start
  have num : (gpr a 0).toNat ∈ [32,33,34,35] := by rw [clock.request.syscall]; decide
  have pc : TlsHelperPC a.RIP := by
    rw [clock.request.pos.ip]
    unfold TlsHelperPC
    decide
  have low : a.RIP.toNat < 0x100004c6e := by rw [clock.request.pos.ip]; decide
  rcases obs.helperStackAtCut (k := k) (top := (stackPtr s).toNat)
      (clockDestinations clock room) num pc (fun _ _ _ here => clockHeap clock room here) low
      (clockStackOutput clock room) with
    done | ⟨l,il,lt,steps,j,ij,jl,_,_,_,⟨b,v,after,system,response⟩,sources,above⟩
  · exact .inl done
  · exact .inr ⟨l,il,lt,steps,Nat.lt_of_le_of_lt ij jl,b,v,after,system,response,
      fun m im ml user => (sources m im ml user).trans clock.request.pos.ip,above⟩

theorem helperClockStack [zone : SiteScope] (run : Run r k t)
    (call : CertClockCall (zone := zone) s u a ra)
    (room : Launch.Machine.srcEnd + 48 ≤ (stackPtr s).toNat)
    (lo : k ≤ i) (hi : i ≤ t) (start : Boundary r i a) :
    Through (HelperStep r k t) (HelperCut r) i t fun l =>
      i < l ∧ ∃ b v, Boundary r l b ∧ (physicalEnv r k t).syscall a b ∧
        Clock.Response a b v ∧
        (∀ j, i ≤ j → j < l → serviceUser r j = true → (slotCpu r j).RIP = pcAt 0x279) ∧
        LibFoot.Above r i l (stackPtr s).toNat :=
  (helperClockStackAtCut (zone := zone) run call room lo hi start).imp_left
    (fun cut => ⟨cut.1,cut.2.1⟩)

end JobChannel.HTTPS.Agent.ServiceElf.Transport.ServiceTrace

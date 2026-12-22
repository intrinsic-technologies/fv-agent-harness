import Harness.Proofs.ProcessServiceCallsStack

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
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

variable {r : KernelRun} {i k t top limit ra : Nat} {s u a : Slot.CPU}
  {Q : Nat → Nat → Prop}

private theorem beforeReturn {m : Nat} (h : Observed r i t a Q) (mt : m ≤ t) :
    During (fun q => serviceUser r q = true → Boundary r q a) i m ∨
    ∃ l, l ≤ m ∧ During (fun q => serviceUser r q = true → Boundary r q a) i l ∧
      ∃ j, i ≤ j ∧ j < l ∧ Boundary r j a ∧ Entered r j t a ∧ Resumed r j l ∧ Q j l := by
  rcases h with ⟨tries,_⟩ | ⟨j,ij,_,tries,_,here,entry,result⟩
  · exact .inl fun q iq qm user =>
      (tries q iq (Nat.lt_of_lt_of_le qm mt) (serviceUser_iff.mp user)).1
  have cover {l : Nat} (away : Away r.state 0 j l) :
      During (fun q => serviceUser r q = true → Boundary r q a) i l := by
    intro q iq ql user
    rcases Nat.lt_trichotomy q j with early | rfl | late
    · exact (tries q iq early (serviceUser_iff.mp user)).1
    · exact here
    · exact (away q late ql (serviceUser_iff.mp user)).elim
  rcases result with away | ⟨l,_,back,done⟩
  · exact .inl fun q iq qm => cover away q iq (by omega)
  rcases Nat.le_total m l with ml | lm
  · exact .inl fun q iq qm => cover back.next.away q iq (Nat.lt_of_lt_of_le qm ml)
  · exact .inr ⟨l,lm,cover back.next.away,j,ij,back.next.order,here,entry,back,done⟩

theorem Observed.helperDepthAtCut (h : Observed r i t a Q) (dst : Destinations a)
    (num : (gpr a 0).toNat ∈ [32,33,34,35]) (pc : TlsHelperPC a.RIP)
    (heap : ∀ j, i ≤ j → j < t → Boundary r j a → LibFields.HeapIssue r j)
    (low : a.RIP.toNat < 0x100004c6e)
    (output : LibFields.Destination a (fun q n => 0 < n → q.toNat + n ≤ top))
    (upper : (stackPtr a).toNat ≤ limit) :
    Through (HelperStep r k t) (fun m => HelperCut r m ∧
      During (fun q => serviceUser r q = true → (stackPtr (slotCpu r q)).toNat ≤ limit) i m ∧
      LibFoot.Above r i m top) i t fun l =>
      ∃ j, i ≤ j ∧ j < l ∧ Boundary r j a ∧ Entered r j t a ∧ Resumed r j l ∧ Q j l ∧
        (∀ q, i ≤ q → q < l → serviceUser r q = true → (slotCpu r q).RIP = a.RIP) ∧
        During (fun q => serviceUser r q = true → (stackPtr (slotCpu r q)).toNat ≤ limit) i l ∧
        LibFoot.Above r i l top := by
  have depth {l : Nat} (path : During (fun q => serviceUser r q = true → Boundary r q a) i l) :
      During (fun q => serviceUser r q = true → (stackPtr (slotCpu r q)).toNat ≤ limit) i l := by
    intro q iq ql user
    have same : stackPtr (slotCpu r q) = stackPtr a := (path q iq ql user).projection.sp
    rw [same]
    exact upper
  rcases h.helperStackAtCut (k := k) (top := top) dst num pc heap low output with
    ⟨steps,cut,above⟩ | ⟨m,im,mt,steps,j,ij,jm,here,entry,back,done,sources,above⟩
  · rcases beforeReturn h (Nat.le_refl t) with path |
      ⟨l,lt,path,j,ij,jl,here,entry,back,done⟩
    · exact .inl ⟨steps,cut,depth path,above⟩
    · exact .inr ⟨l,Nat.le_trans ij (Nat.le_of_lt jl),lt,
        fun q iq ql => steps q iq (Nat.lt_of_lt_of_le ql lt),j,ij,jl,here,entry,back,done,
        fun q iq ql user => (path q iq ql user).projection.rip,depth path,
        above.restrict (Nat.le_refl _) lt⟩
  · rcases beforeReturn h mt with path | ⟨l,lm,path,p,ip,pl,atP,issued,ret,response⟩
    · exact .inr ⟨m,im,mt,steps,j,ij,jm,here,entry,back,done,sources,depth path,above⟩
    · exact .inr ⟨l,Nat.le_trans ip (Nat.le_of_lt pl),Nat.le_trans lm mt,
        fun q iq ql => steps q iq (Nat.lt_of_lt_of_le ql lm),p,ip,pl,atP,issued,ret,response,
        fun q iq ql user => (path q iq ql user).projection.rip,depth path,
        above.restrict (Nat.le_refl _) lm⟩

theorem Observed.helperDepth (h : Observed r i t a Q) (dst : Destinations a)
    (num : (gpr a 0).toNat ∈ [32,33,34,35]) (pc : TlsHelperPC a.RIP)
    (heap : ∀ j, i ≤ j → j < t → Boundary r j a → LibFields.HeapIssue r j)
    (low : a.RIP.toNat < 0x100004c6e)
    (output : LibFields.Destination a (fun q n => 0 < n → q.toNat + n ≤ top))
    (upper : (stackPtr a).toNat ≤ limit) :
    Through (HelperStep r k t) (HelperCut r) i t fun l =>
      ∃ j, i ≤ j ∧ j < l ∧ Boundary r j a ∧ Entered r j t a ∧ Resumed r j l ∧ Q j l ∧
        (∀ q, i ≤ q → q < l → serviceUser r q = true → (slotCpu r q).RIP = a.RIP) ∧
        During (fun q => serviceUser r q = true → (stackPtr (slotCpu r q)).toNat ≤ limit) i l ∧
        LibFoot.Above r i l top :=
  (h.helperDepthAtCut (k := k) (top := top) (limit := limit) dst num pc heap low output upper).imp_left
    (fun cut => ⟨cut.1,cut.2.1⟩)

theorem helperClockStackDepthAtCut [zone : SiteScope] (run : Run r k t)
    (call : CertClockCall (zone := zone) s u a ra)
    (room : Launch.Machine.srcEnd + 48 ≤ (stackPtr s).toNat)
    (lo : k ≤ i) (hi : i ≤ t) (start : Boundary r i a) :
    Through (HelperStep r k t) (fun m => HelperCut r m ∧
      During (fun q => serviceUser r q = true →
        (stackPtr (slotCpu r q)).toNat ≤ (stackPtr s).toNat) i m ∧
      LibFoot.Above r i m (stackPtr s).toNat) i t fun l =>
      i < l ∧ ∃ b v, Boundary r l b ∧ (physicalEnv r k t).syscall a b ∧
        Clock.Response a b v ∧
        (∀ j, i ≤ j → j < l → serviceUser r j = true → (slotCpu r j).RIP = pcAt 0x279) ∧
        During (fun q => serviceUser r q = true →
          (stackPtr (slotCpu r q)).toNat ≤ (stackPtr s).toNat) i l ∧
        LibFoot.Above r i l (stackPtr s).toNat := by
  have clock := call.toClockCall
  have obs := clockObserved run.horizon run.view run.dispatch clock lo hi start
  have num : (gpr a 0).toNat ∈ [32,33,34,35] := by rw [clock.request.syscall]; decide
  have pc : TlsHelperPC a.RIP := by
    rw [clock.request.pos.ip]
    unfold TlsHelperPC
    decide
  have low : a.RIP.toNat < 0x100004c6e := by rw [clock.request.pos.ip]; decide
  have upper : (stackPtr a).toNat ≤ (stackPtr s).toNat := by
    have size := clock.request.size
    have depth := clock.depth
    omega
  rcases obs.helperDepthAtCut (k := k) (top := (stackPtr s).toNat)
      (clockDestinations clock room) num pc (fun _ _ _ here => clockHeap clock room here) low
      (clockStackOutput clock room) upper with
    cut | ⟨l,il,lt,steps,j,ij,jl,_,_,_,⟨b,v,after,system,response⟩,sources,depth,above⟩
  · exact .inl cut
  · exact .inr ⟨l,il,lt,steps,Nat.lt_of_le_of_lt ij jl,b,v,after,system,response,
      fun m im ml user => (sources m im ml user).trans clock.request.pos.ip,depth,above⟩

theorem helperClockStackDepth [zone : SiteScope] (run : Run r k t)
    (call : CertClockCall (zone := zone) s u a ra)
    (room : Launch.Machine.srcEnd + 48 ≤ (stackPtr s).toNat)
    (lo : k ≤ i) (hi : i ≤ t) (start : Boundary r i a) :
    Through (HelperStep r k t) (HelperCut r) i t fun l =>
      i < l ∧ ∃ b v, Boundary r l b ∧ (physicalEnv r k t).syscall a b ∧
        Clock.Response a b v ∧
        (∀ j, i ≤ j → j < l → serviceUser r j = true → (slotCpu r j).RIP = pcAt 0x279) ∧
        During (fun q => serviceUser r q = true →
          (stackPtr (slotCpu r q)).toNat ≤ (stackPtr s).toNat) i l ∧
        LibFoot.Above r i l (stackPtr s).toNat :=
  (helperClockStackDepthAtCut (zone := zone) run call room lo hi start).imp_left
    (fun cut => ⟨cut.1,cut.2.1⟩)

end JobChannel.HTTPS.Agent.ServiceElf.Transport.ServiceTrace

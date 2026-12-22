import Harness.Proofs.ProcessServiceCallsBoundary
import Harness.Proofs.ProcessServiceCallsAdvance

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.ServiceTrace
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {i j k t ra : Nat} {s u a : Slot.CPU}

private theorem later (p : Horizon r k t) (view : ViewAt r k t)
    (lo : k ≤ j) (lt : j < t) (here : Boundary r j a) (entry : Entered r j t a) :
    Away r.state 0 j (t+1) ∨ ∃ l, l ≤ t ∧ Resumed r j l := by
  rcases entry.later with gap | back
  · by_cases user : User r.state t 0
    · have next : Next r.state 0 j t :=
        ⟨here.user,lt,gap,user,(servicePid p.kernel p.cov user).trans
          (servicePid p.kernel (p.cov.mono (by omega)) here.user).symm⟩
      exact .inr ⟨t,Nat.le_refl _,p.resumed view lo (Nat.le_refl _)
        (by rw [Kernel.Proofs.Direct.pin_eq_pinned]; exact entry.call) next⟩
    · left
      intro m jm mt
      rcases Nat.lt_or_ge m t with before | atEnd
      · exact gap m jm before
      · obtain rfl : m = t := by omega
        exact user
  · exact .inr back

theorem dispatch : Dispatch := by
  intro r k i t a p view issue code lo hi start
  rcases retry (Q := fun j => Entered r j t a) p view lo hi start
      (fun j ij lt here => issue (by omega) lt here code) (.inr code) with
      done | ⟨j,ij,jt,steps,lt,here,entry⟩
  · exact .inl done
  refine .inr ⟨j,ij,jt,steps,lt,here,entry,?_⟩
  rcases later p view (by omega) lt here entry with gap | ⟨l,bound,ret⟩
  · exact .inl gap
  · exact .inr ⟨l,bound,ret,trivial⟩

theorem clockOutputSpan (call : ClockCall s u a ra) :
    Window.Span Slot.pages (gpr a 6).toNat 16 := by
  have first : Window.Span Slot.pages (gpr a 6).toNat 8 := call.request.slot₁.safe
  have second : Window.Span Slot.pages (bump (gpr a 6) 8).toNat 8 := call.request.slot₂.safe
  rw [Window.advanced first (Nat.le_refl _)] at second
  intro d lt
  by_cases low : d < 8
  · exact first d low
  have h := second (d-8) (by omega)
  rw [show (gpr a 6).toNat + 8 + (d-8) = (gpr a 6).toNat + d by omega] at h
  exact h

theorem clockObserved (p : Horizon r k t) (view : ViewAt r k t)
    (issue : Dispatches r k t) (call : ClockCall s u a ra) (lo : k ≤ i)
    (hi : i ≤ t) (start : Boundary r i a) :
    Observed r i t a fun _ l => ∃ b v, Boundary r l b ∧
      (physicalEnv r k t).syscall a b ∧ Clock.Response a b v := by
  rcases dispatch p view issue (codeAt call.request.pos Ops.pinned279) lo hi start with
    done | ⟨j,ij,jt,steps,lt,here,entry,outcome⟩
  · exact .inl done
  refine .inr ⟨j,ij,jt,steps,lt,here,entry,?_⟩
  rcases outcome with gap | ⟨l,bound,ret,_⟩
  · exact .inl gap
  have ord := ret.next.order
  have number := here.number (i := 32) call.request.syscall
  have result := view.clock 0 j l (by omega) (by omega) entry.call ret.next number
  have live : BoundaryBacked 0 (r.state l) :=
    view.backed 0 l (by omega) (by omega) ret.next.stop
  obtain ⟨b,back⟩ := resumeClock here.agree call.request.pos.ready here.mapped live
    ret.restore call.request.syscall (clockOutputSpan call)
  have ip : b.RIP = pcAt 0x27b := by
    rw [back.ip,entry.pc,call.request.pos.ip]
    rfl
  obtain ⟨value,resp⟩ := clockReply (a := a) (b := b) result back.ready ip
    back.sp back.saved back.delta back.result
  have after := ret.boundary view (by omega) bound back
  exact .inr ⟨l,bound,ret,b,value,after,⟨j,l,by omega,bound,here,entry.call,ret.next,after⟩,resp⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.ServiceTrace

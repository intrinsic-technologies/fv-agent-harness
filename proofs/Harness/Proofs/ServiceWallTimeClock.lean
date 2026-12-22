import Harness.Proofs.ServiceWallTimeBody

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView Kernel.Spec.PacketFilter
open _root_.Harness.Spec.Headline (WireFromTls)
open _root_.Harness.Proofs.Headline.Transport (Socket)
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k n t : Nat} {a b : Slot.CPU}
  {cfg : FilterConfig} {z : Socket}

theorem WallTime.span (w₁ : DataWritable a (gpr a 6) 8)
    (w₂ : DataWritable a (gpr a 6 + 8) 8) : Window.Span Slot.pages (gpr a 6).toNat 16 := by
  have first : Window.Span Slot.pages (gpr a 6).toNat 8 := w₁.safe
  have second : Window.Span Slot.pages (bump (gpr a 6) 8).toNat 8 := w₂.safe
  rw [Window.advanced first (Nat.le_refl _)] at second
  intro i lt
  by_cases low : i < 8
  · exact first i low
  have h := second (i-8) (by omega)
  rw [show (gpr a 6).toNat + 8 + (i-8) = (gpr a 6).toNat + i by omega] at h
  exact h

theorem WallTime.replyAt {j l : Nat} (view : ViewAt r k t) (lo : k ≤ j)
    (here : Boundary r j a) (entry : Entered r j t a)
    (ret : Resumed r j l) (hi : l ≤ t)
    (pos : Http.Cpu.At a 0x12a6) (num : gpr a 0 = 32)
    (w₁ : DataWritable a (gpr a 6) 8) (w₂ : DataWritable a (gpr a 6 + 8) 8) :
    ∃ b value, Boundary r l b ∧ (physicalEnv r k t).syscall a b ∧
      Secure.Wall.Response a b value := by
  have number := here.number (i := 32) num
  have ord := ret.next.order
  have result := view.clock 0 j l (by omega) (by omega) entry.call ret.next number
  have live : BoundaryBacked 0 (r.state l) :=
    view.backed 0 l (by omega) (by omega) ret.next.stop
  obtain ⟨b,back⟩ := resumeClock here.agree pos.ready here.mapped live
    ret.restore num (WallTime.span w₁ w₂)
  have ip : b.RIP = pcAt 0x12a8 := by rw [back.ip,entry.pc,pos.ip]; rfl
  have sample : ∃ value, Secure.Wall.Response a b value := by
    rcases result with ⟨err,_⟩ | ⟨_,zero,_⟩
    · refine ⟨.error,back.ready,ip,back.sp,back.saved,back.delta,?_⟩
      change (gpr b 0).msb = true
      rw [back.result]
      rcases err with ⟨_,bad⟩ | ⟨_,bad,_⟩ <;> rw [bad] <;> decide
    · exact ⟨.sample (memLoad b.external (gpr a 6) 64)
        (memLoad b.external (gpr a 6 + 8) 64),back.ready,ip,back.sp,back.saved,back.delta,
        back.result.trans zero,rfl,rfl⟩
  obtain ⟨value,resp⟩ := sample
  have after := ret.boundary view (by omega) hi back
  exact ⟨b,value,after,⟨j,l,lo,hi,here,entry.call,ret.next,after⟩,resp⟩

theorem WallTime.reply {d m : Nat} (view : ViewAt r k t)
    (here : Boundary r (k+d) a) (entry : Entered r (k+d) t a)
    (ret : Resumed r (k+d) (k+m)) (hi : k+m ≤ t)
    (pos : Http.Cpu.At a 0x12a6) (num : gpr a 0 = 32)
    (w₁ : DataWritable a (gpr a 6) 8) (w₂ : DataWritable a (gpr a 6 + 8) 8) :
    ∃ b value, Boundary r (k+m) b ∧ (physicalEnv r k t).syscall a b ∧
      Secure.Wall.Response a b value :=
  WallTime.replyAt view (by omega) here entry ret hi pos num w₁ w₂

theorem Linked.wallClock (h : Linked r k n t cfg z a) (p : Horizon r k t)
    (view : ViewAt r k t) (dispatch : Dispatches r k t)
    (pos : Http.Cpu.At a 0x12a6) (num : gpr a 0 = 32)
    (w₁ : DataWritable a (gpr a 6) 8) (w₂ : DataWritable a (gpr a 6 + 8) 8) :
    WireFromTls r t ∨ ∃ m b value, n < m ∧ Linked r k m t cfg z b ∧
      (physicalEnv r k t).syscall a b ∧ Secure.Wall.Response a b value ∧
      NoSend r (k+n) (k+m) := by
  have site : CallbackSite a.RIP := by rw [pos.ip]; decide
  rcases h.issueQuiet p dispatch (codeAt pos Ops.pinned12a6) site with done |
    ⟨d,lo,lt,here,entry,prior⟩
  · exact .inl done
  have number := here.toBoundary.number (i := 32) num
  rcases here.nonSend p entry (by rw [number]; decide) with done | ⟨m,ord,hi,ret,cut⟩
  · exact .inl done
  obtain ⟨b,value,after,edge,resp⟩ := WallTime.reply view here.toBoundary entry ret hi pos num w₁ w₂
  exact .inr ⟨m,b,value,by omega,⟨after,cut,hi⟩,edge,resp,
    prior.join (.kernel entry.call ret.next (here.agree.regs.rip ▸ site))⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport

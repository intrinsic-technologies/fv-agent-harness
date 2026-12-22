import Harness.Proofs.ProcessTransportInitBytes

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Init
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu
open _root_.Harness.Spec.Headline (WireFromTls)
open _root_.Harness.Proofs.Headline.Transport (Socket)
open Kernel.Spec.PacketFilter (FilterConfig)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {s u v w : Slot.CPU} {i j f ra len : Nat} {arg : Word}
    {r : KernelRun} {k m n t : Nat} {cfg : FilterConfig} {z : Socket}

structure Stage (s v : Slot.CPU) (j : Nat) : Prop where
  state : Secure.Setup.State v j
  sp : stackPtr v = stackPtr s
  saved : Kept s v
  delta : Secure.Delta s v (stackPtr s).toNat
  flags : Secure.SameFlags s v
  same : SameTransport s v
  clear : Initialized s → Initialized v

theorem Stage.join (a : Stage s u i) (b : Stage u v j) : Stage s v j :=
  ⟨b.state,b.sp.trans a.sp,thenKept a.saved b.saved,
    a.delta.join (b.delta.widen (by rw [a.sp]; exact Nat.le_refl _)),a.flags.then b.flags,a.same.trans b.same,b.clear ∘ a.clear⟩

theorem Caller.resume (c : Caller s u f ra arg) (p : Secure.Setup.State s i)
    (out : Complete u v len) (target : Target i ra arg len) : Stage s v ra := by
  have sp := out.sp.trans c.sp
  have keep := thenKept c.saved out.saved
  have dist := c.dist
  have delta := c.delta.join (out.delta.widen (by omega))
  have flags : Secure.SameFlags s v := c.flags.then out.flags
  have state := p.carry (.stable delta sp flags) out.ready (out.ip.trans c.frame.bank.top)
    ((keep 3 (by decide)).trans p.bx) (keep 14 (by decide)) (keep 5 (by decide))
  exact ⟨state,sp,keep,delta,flags,c.same.trans out.same,target.advance p.rip c out⟩

def Progress (r : KernelRun) (k n t : Nat) (cfg : FilterConfig) (z : Socket)
    (s : Slot.CPU) (j : Nat) : Prop :=
  WireFromTls r t ∨ ∃ m v, n < m ∧ Linked r k m t cfg z v ∧ Stage s v j

theorem Progress.next (a : Progress r k n t cfg z s i)
    (b : ∀ {m u}, Linked r k m t cfg z u → Secure.Setup.State u i →
      Progress r k m t cfg z u j) : Progress r k n t cfg z s j := by
  rcases a with done | ⟨m,u,lt,mid,first⟩
  · exact .inl done
  rcases b mid first.state with done | ⟨l,v,more,last,second⟩
  · exact .inl done
  exact .inr ⟨l,v,Nat.lt_trans lt more,last,first.join second⟩

theorem Caller.invoke (p : Secure.Setup.State s i) (cut : Horizon r k t)
    (view : ViewAt r k t) (forms : ExecutesForms r t)
    (entry : WireFromTls r t ∨ ∃ m, n < m ∧ Linked r k m t cfg z u ∧ Caller s u f ra arg)
    (wrapper : Launch.Machine.Frame u f 1 [pcAt ra] → ∃ a, Tail u a len (pcAt ra))
    (target : Target i ra arg len)
    (lo : 0x100160130 ≤ arg.toNat := by decide)
    (hi : arg.toNat + len ≤ 0x100160678 := by decide)
    (limit : (pcAt ra).toNat < memoryLimit Slot.Mem := by decide)
    (safe : SafeReturn (pcAt ra) := by decide) : Progress r k n t cfg z s ra := by
  rcases entry with done | ⟨a,lt,atCall,call⟩
  · exact .inl done
  obtain ⟨b,tail⟩ := wrapper call.frame
  have obj : Object u len := by unfold Object; rw [call.argEq]; exact ⟨lo,hi⟩
  rcases tail.run call.frame call.high obj cut view forms atCall limit safe with done |
      ⟨l,v,more,last,_,out⟩
  · exact .inl done
  exact .inr ⟨l,v,Nat.lt_trans lt more,last,call.resume p out target⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Init

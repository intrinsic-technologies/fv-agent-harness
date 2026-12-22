import Harness.Proofs.ProcessTransportAppFinishNotify
import Harness.Proofs.ProcessTransportAppFinishBody

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppFinish
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec.Guarantees Kernel.Spec.PacketFilter
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Spec.ServiceSlot (SecureForeign)
open ServiceElf.Ops Http.Cpu Secure
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {r : KernelRun} {k n m t : Nat} {cfg : FilterConfig} {z : Socket}
    {s u v : Slot.CPU} {vs : List Word}

variable {a : Mode}

theorem Driver.finish (d : Driver a cfg) (link : a.visit n z s)
    (p : Point s 0x181f 9 [pcAt 0x1b97])
    (room : globalEnd + 344 ≤ (stackPtr s).toNat)
    (verified : memLoad s.external verifiedAddr 8 = 1 → memLoad s.external connectedAddr 8 = 1)
    (online : memLoad s.external connectedAddr 8 = 1 → a.active n z s)
    (addr : a.stack ((stackPtr s).toNat - 24)) :
    a.cut ∨ ∃ m y u, n < m ∧ a.visit m y u ∧ Done s u z y := by
  obtain ⟨b,pb,hb,gb,mb⟩ := AppFinish.startedTest p
  have start := Saved.read gb mb
  split at pb
  · rename_i skip
    have no : memLoad s.external startedAddr 8 ≠ 1 := by simpa using skip
    obtain ⟨u,wu,here,sp,kept,mu⟩ := quickReturn pb.toFrame
    rcases d.ordinary link (hb.path.join wu) (by rw [p.rip,here.ip]; decide) with
      cut | ⟨m,lt,last⟩
    · exact .inl cut
    exact .inr ⟨m,z,u,lt,last,here.ready,here.ip,by rw [sp,start.sp],thenKept start.kept kept,
      .same (mu.trans mb),fun yes => (no yes).elim,fun _ => ⟨mu.trans mb,rfl⟩,
      fun yes => (no yes).elim⟩
  rename_i started
  have one : memLoad s.external startedAddr 8 = 1 := by simpa using started
  obtain ⟨c,w,pc,wc,ec,dc,spc,dist,fc,tc,kc⟩ := enterStack pb
  have pre := (hb.clean (by rw [pb.rip]; decide)).join wc
  rcases d.running link (hb.path.join ec) pre (by rw [p.rip]; decide) ((sameMemory mb).trans tc)
      (by rw [p.rip,pc.rip]; decide) with cut | ⟨i,li,ic,active⟩
  · exact .inl cut
  have flags := start.flags.then fc
  have conn := flags.byte (a := connectedAddr) (.inr (.inl rfl))
  have ver := flags.byte (a := verifiedAddr) (.inl rfl)
  rw [start.sp] at dist
  have frame : a.frame c := by
    unfold Mode.frame
    rw [show (stackPtr c).toNat = (stackPtr s).toNat - 24 by omega]
    exact addr
  rcases d.maybeAlert ic pc (by rw [conn,ver]; exact verified)
      (fun yes => active (online (conn.symm.trans yes))) frame ⟨_,_,_,rfl⟩ with
      cut | ⟨j,y,e,lj,je,pe,se,wait⟩
  · exact .inl cut
  have space : globalEnd + 320 ≤ (stackPtr e).toNat := by rw [se.sp]; omega
  rcases d.cleanup je pe space wait (a.move frame se.sp) with cut | ⟨l,x,f,ll,lf,pf,sf⟩
  · exact .inl cut
  obtain ⟨u,wu,here,spu,mu,bx,bp,ku⟩ := leaveStack pf
  rcases d.ordinary lf wu (by rw [pf.rip,here.ip]; decide) with cut | ⟨m,lm,last⟩
  · exact .inl cut
  have preDelta := start.delta.join (start.sp ▸ dc)
  have middle := se.delta.join (se.sp ▸ sf.delta)
  have delta := preDelta.join (middle.widen (Nat.le.intro dist))
  refine .inr ⟨m,x,u,by omega,last,here.ready,here.ip,?_,?_,delta.join (.same mu),
    fun _ => by rw [mu]; exact sf.scrub,fun ne => (ne one).elim,?_⟩
  · rw [spu,sf.sp,se.sp,spc,start.sp]
  · intro j hj
    by_cases b3 : j = 3
    · subst j
      rw [bx,gb]
    by_cases b5 : j = 5
    · subst j
      rw [bp,gb]
    have free : ∀ r ∈ preserved, r ≠ 3 → r ≠ 5 → r ∉ ([3,4,5] : List Reg) := by decide
    rw [ku j (free j hj b3 b5),sf.kept j hj b3,se.kept j hj,kc j hj b5,gb]
  · intro _ yes
    have hit := se.flags.byte (a := connectedAddr) (.inr (.inl rfl))
    obtain ⟨sock,idle⟩ := sf.idle (hit.trans (conn.trans yes))
    exact ⟨sock.preserve (d.reach last).tracked.valid.1 (sameMemory mu),idle⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppFinish

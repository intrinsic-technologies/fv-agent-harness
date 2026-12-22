import Harness.Proofs.HighMainWriteSpec
import Harness.Proofs.HighMainCertSpec
import Harness.Proofs.ProcessServiceCalls

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain

open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open AppWalk (config)
open Http.Cpu
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

theorem failureArea : FailureArea := by
  intro root origin o s ret h
  have span : Window.Span Slot.pages (pushAddr o).toNat 8 := h.pending.frame.1.mem.1
  have last := span 7 (by decide)
  simp only [Window.IsMapped,Window.startVA,Window.extent,Slot.pages,decide_eq_true_eq] at last
  have high : 0x103ef1000 + 32 ≤ (pushAddr o).toNat := h.high
  right
  change 0x103ef0000 ≤ (gpr s 5 + (-8#64)).toNat ∧
    (gpr s 5 + (-8#64)).toNat + 5 ≤ 0x103ff0000
  rw [h.pending.bp,←BitVec.sub_eq_add_neg,BitVec.toNat_sub_of_le]
  · change 0x103ef0000 ≤ (pushAddr o).toNat - 8 ∧
      (pushAddr o).toNat - 8 + 5 ≤ 0x103ff0000
    omega
  · change 8 ≤ (pushAddr o).toNat
    omega

variable {r : KernelRun} {k n t : Nat} {z : Socket} {s : Slot.CPU} {p : Code.Port}

private theorem writeStep (move : HighSys.Move) (request : PortRequest)
    (history : ServiceCalls) (calls : HighSys.LinkedCalls)
    (run : Run r k t) (link : Linked r k n t (config r k) z s)
    (write : p.fd = 1) (here : At s p.top) (ready : p.ready s)
    (lt : p.used s < (p.limit s).toNat) (area : Slot.Area (p.base s) (p.limit s).toNat) :
    Next r k n t z fun u =>
      ∃ a b bs, Code.Port.Result (physicalEnv r k t) p s a b u bs := by
  obtain ⟨a,path,args,post⟩ := move here ready lt
  have req := request path.toAt args lt area (fun read => absurd (write.symm.trans read) (by decide))
  have sim : Simulates r k t :=
    fun {_ _} edge => run.horizon.simulates run.view run.forms edge
  rcases link.walk run.horizon sim path.walk with done | ⟨j,le,site⟩
  · exact .inl done
  obtain ⟨ed,pin⟩ := run.pin
  have past := history pin run.horizon run.first run.view run.tls run.forms run.dispatch
    run.sends (Nat.le_add_right _ _) site.bound site.user
  rcases calls run.horizon run.first run.view past site req with done | ⟨m,b,bs,later,back,_,ret⟩
  · exact .inl done
  obtain ⟨u,after,result⟩ := post ret.trap
  rcases back.walk run.horizon sim after.walk with done | ⟨l,bound,last⟩
  · exact .inl done
  exact .inr ⟨l,u,by omega,last,a,b,bs,result⟩

theorem writeLoop (move : HighSys.Move) (request : PortRequest)
    (history : ServiceCalls) (calls : HighSys.LinkedCalls)
    (run : Run r k t) (link : Linked r k n t (config r k) z s)
    (write : p.fd = 1) (here : At s p.top) (ready : p.ready s)
    (lt : p.used s < (p.limit s).toNat) (area : Slot.Area (p.base s) (p.limit s).toNat)
    (I : Slot.CPU → Prop) (init : I s)
    (keep : ∀ {v a b u : Slot.CPU} {bs : Bytes}, I v →
      Code.Port.Result (physicalEnv r k t) p v a b u bs → I u) :
    Next r k n t z fun u => I u ∧ (At u p.abort ∨ At u p.done) := by
  suffices ∀ fuel : Nat, (p.limit s).toNat - p.used s ≤ fuel →
      Next r k n t z fun u => I u ∧ (At u p.abort ∨ At u p.done) from
    this _ (Nat.le_refl _)
  intro fuel
  induction fuel generalizing n s with
  | zero => intro bound; omega
  | succ fuel ih =>
    intro bound
    rcases writeStep move request history calls run link write here ready lt area with
      done | ⟨m,u,later,next,a,b,bs,result⟩
    · exact .inl done
    have inv := keep init result
    by_cases empty : bs.length = 0
    · exact .inr ⟨m,u,later,next,inv,.inl (result.error empty).1⟩
    by_cases more : p.used u < (p.limit u).toNat
    · have top := result.atNext
      have left := more
      rw [result.used,result.limit] at left
      rw [Code.Port.next,ite_eq_right empty,ite_eq_left left] at top
      have mapped : Slot.Area (p.base u) (p.limit u).toNat := by
        rw [result.base,result.limit]; exact area
      have fewer : (p.limit u).toNat - p.used u ≤ fuel := by
        rw [result.used,result.limit]; omega
      rcases ih next top result.ready more mapped inv fewer with done | ⟨l,v,after,last,out⟩
      · exact .inl done
      exact .inr ⟨l,v,Nat.lt_trans later after,last,out⟩
    · have full : p.used u = (p.limit u).toNat := by
        have room := result.room.2
        rw [result.used,result.limit] at more ⊢
        omega
      exact .inr ⟨m,u,later,next,inv,.inr (result.complete empty full)⟩

theorem failureWrite (move : HighSys.Move) (request : PortRequest)
    (history : ServiceCalls) (calls : HighSys.LinkedCalls) : FailureWrite := by
  intro r k n t z root origin o s ret run link send
  rcases writeLoop move request history calls run link (p := .failure) rfl send.here
      send.ready send.lt (failureArea send) (fun u => Code.Failure.Caller root origin o u ret)
      send.toCaller (fun h result => h.next result) with done | ⟨m,u,later,next,caller,stop⟩
  · exact .inl done
  exact .inr ⟨m,u,later,next,caller,stop.elim id id⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain

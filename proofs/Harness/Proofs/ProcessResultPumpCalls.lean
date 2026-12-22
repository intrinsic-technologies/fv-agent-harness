import Harness.Proofs.ProcessResultPumpFrame
import Harness.Proofs.ProcessResultPumpSetup
import Harness.Proofs.ProcessResultPumpBranches

set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2500000
set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ProcessResults.Run.DrainLoop
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared Harness.Spec.Headline Harness.Spec.Runtime
open _root_.JobChannel.Harness
open Harness.Proofs.ProcessDisclosure

open ToolsEffects (body1c35 body1c35Found)
variable {s t u origin : CPU}

variable {a : Tools.Action} {f : Frame} {pc next : Nat} {pid : Int} {xs ys : Bytes}
  {r : KernelRun} {k n : Nat} {e : ResultIO.Event}
variable {i j : Nat} {stop : Prop} {live : Live} {es : List ResultIO.Event}

theorem beginDrain (h : Parent a s t 0x1c78) (child : (gpr t 14).toInt = pid)
    (fd : memLoad t.external (gpr t 5 + (-48#64)) 32 = 2) :
    ∃ u, ProcessTools.Path ProcessTools.OffGate t u ∧ AtLoop a s u 0x1cb9 pid [] := by
  obtain ⟨u,p,u4,u5,u14,u3,u15,u12⟩ :=
    parentStart ⟨h.ready,h.ip,wide,h.buf.image.code body1c35Found⟩
  have sp : stackPtr u = stackPtr t := u4
  refine ⟨u,pumpRoute p.route,⟨h.toSavedSlots.trans (.same sp p.mem),p.ready,p.rip,
    h.buf.same p.mem,?_,?_⟩,?_,?_,?_,u15,?_,by decide,Resident.nil⟩
  · rw [u5,h.bp,sp]
  · rw [p.mem]; exact h.path
  · rw [p.mem,u5]; exact fd
  · rw [u14]; exact child
  · rw [u12,u5]
  · rw [u3]; rfl

private theorem readRequests (h : AtLoop a s t 0x1cc7 pid xs) (entry : Entry s f a)
    (nr : gpr t 0 = 0) (fd : gpr t 7 = 2) (ptr : gpr t 6 = 0x100040350)
    (count : gpr t 2 = 8192) :
    Request t 0x1cc7 ∧ PumpCall t ∧ (∀ j, destinations t j → scratch t xs j) := by
  have span : destinations t = SpanAt 0x100040350 4096 := by
    funext j
    rw [destinations,nr,ptr,count]
    rfl
  have lim := h.space entry
  unfold StackRoom at lim
  have base : (0x100040350 : Word).toNat = 0x100040350 := rfl
  refine ⟨⟨h.ready,h.buf.image,h.ip,by decide,by rw [nr]; decide,fun _ => fd,?_⟩,
    ⟨by rw [nr]; decide,fun _ => fd,?_⟩,?_⟩
  · intro j hit
    rw [span,SpanAt] at hit
    exact .inl (by omega)
  · intro bad
    rw [nr] at bad
    exact False.elim ((by decide : (0#64) ≠ 30) bad)
  · rw [span]
    unfold SpanAt scratch
    intros
    omega

theorem runRead (session : PumpSession r k n i f a live stop)
    (entry : Entry s f a) (before : PumpPrefix r k es)
    (now : live es j t) (h : AtLoop a s t 0x1cb9 pid xs) :
    stop ∨ ∃ (e : ResultIO.Event) (u : CPU), j < e.resume ∧ live (es ++ [e]) e.resume u ∧
      AtLoop a s u 0x1cc9 pid xs ∧ Capture.Reading r e ∧ e.buf r = 0x100040350 ∧
      (gpr u 0).toInt = e.code r := by
  obtain ⟨b,p,b4,b5,b14,b12,b15,b3,nr,arg,src,count⟩ := pipeRead h.site (h.readable entry)
  have hb := h.go entry p b4 b5 b14 b12 b15 b3
  have fd : gpr b 7 = 2 := by rw [arg,h.fd]; rfl
  have ptr := src.trans h.io
  obtain ⟨req,guard,safe⟩ := readRequests hb entry nr fd ptr count
  rcases session.route now (pumpRoute p.route) with done | ⟨m,jm,here⟩
  · exact .inl done
  rcases session.resume here req guard (fun _ => before) with done | ⟨e,u,me,_,ret,after⟩
  · exact .inl done
  have order := ret.next.order
  have rdi : (r.state e.issue).cpu.GPR[7] = gpr b 7 := (ret.before.equal.regs.gpr 7).symm
  have rsi : (r.state e.issue).cpu.GPR[6] = gpr b 6 := (ret.before.equal.regs.gpr 6).symm
  have rdx : (r.state e.issue).cpu.GPR[2] = gpr b 2 := (ret.before.equal.regs.gpr 2).symm
  refine .inr ⟨e,u,by omega,after,hb.returned entry ret safe,⟨?_,?_,?_⟩,?_,ret.result⟩
  · rw [ResultIO.Event.nr,ret.before.rax,nr]; rfl
  · rw [ResultIO.Event.fd,rdi,fd]; rfl
  · rw [ResultIO.Event.len,rdx,count]; rfl
  · rw [ResultIO.Event.buf,rsi,ptr]; rfl

theorem runClose (session : PumpSession r k n i f a live stop)
    (entry : Entry s f a) (before : PumpPrefix r k es)
    (now : live es j t) (h : AtLoop a s t 0x1cff pid xs) :
    stop ∨ ∃ (e : ResultIO.Event) (u : CPU), j < e.resume ∧ live (es ++ [e]) e.resume u ∧
      AtLoop a s u 0x1d10 pid xs ∧ e.nr r = 5 ∧ e.fd r = 2 := by
  obtain ⟨b,p,b4,b5,b14,b12,b15,b3⟩ := finishDrain h.site
  have hb := h.go entry p b4 b5 b14 b12 b15 b3
  obtain ⟨c,q,c4,c5,c14,c12,c15,c3,nr,arg⟩ := parentCloseRead hb.site (hb.readable entry)
  have hc := hb.go entry q c4 c5 c14 c12 c15 c3
  have fd : gpr c 7 = 2 := by rw [arg,hb.fd]; rfl
  have empty (j : Nat) : ¬ destinations c j := by rw [destinations,nr]; exact id
  have req : Request c 0x1d0e :=
    ⟨hc.ready,hc.buf.image,hc.ip,by decide,by rw [nr]; decide,fun _ => fd,
      fun z hit => False.elim (empty z hit)⟩
  have guard : PumpCall c := by
    refine ⟨by rw [nr]; decide,fun _ => fd,?_⟩
    intro bad
    rw [nr] at bad
    exact False.elim ((by decide : (5#64) ≠ 30) bad)
  rcases session.route now (pumpRoute (p.join q).route) with done | ⟨m,jm,here⟩
  · exact .inl done
  rcases session.resume here req guard (fun _ => before) with done | ⟨e,u,me,_,ret,after⟩
  · exact .inl done
  have order := ret.next.order
  have rdi : (r.state e.issue).cpu.GPR[7] = gpr c 7 := (ret.before.equal.regs.gpr 7).symm
  refine .inr ⟨e,u,by omega,after,
    hc.returned entry ret (fun z hit => False.elim (empty z hit)),?_,?_⟩
  · rw [ResultIO.Event.nr,ret.before.rax,nr]; rfl
  · rw [ResultIO.Event.fd,rdi,fd]; rfl

def branch (v : Int) : Nat := if v = -11 then 0x1c90 else if v ≤ 0 then 0x1cff else 0x1cd4

theorem dispatchRead (entry : Entry s f a) (h : AtLoop a s t 0x1cc9 pid xs)
    (code : (gpr t 0).toInt = e.code r) :
    ∃ u, ToolsTrace.Cursor body1c35 t u (branch (e.code r)) ∧ gpr u = gpr t ∧
      AtLoop a s u (branch (e.code r)) pid xs := by
  obtain ⟨b,p,regs⟩ := readRetry h.site
  have again : gpr t 0 = (0xfffffffffffffff5#64) ↔ e.code r = -11 := by
    rw [← BitVec.toInt_inj,code]; rfl
  simp only [beq_iff_eq,again] at p
  unfold branch
  by_cases retry : e.code r = -11
  · rw [ite_eq_left retry] at p ⊢
    exact ⟨b,p,regs,h.same entry p regs⟩
  rw [ite_eq_right retry] at p ⊢
  obtain ⟨u,q,same⟩ := readStop p.toSite
  have test : ((gpr t 0) == 0 || (gpr t 0).msb) = true ↔ e.code r ≤ 0 := by
    constructor
    · intro le
      rw [← code]
      simp only [Bool.or_eq_true,beq_iff_eq] at le
      rcases le with zero | neg
      · rw [zero]; decide
      · exact Int.le_of_lt (BitVec.toInt_neg_of_msb_true neg)
    · intro le
      rw [← code] at le
      rw [← Bool.not_eq_false']
      exact nonpositive _ le
  simp only [regs,test] at q
  exact ⟨u,p.join q,same.trans regs,h.same entry (p.join q) (same.trans regs)⟩

end JobChannel.HTTPS.Agent.ProcessResults.Run.DrainLoop

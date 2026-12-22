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

private theorem afterStore {x : Word} {v : BitVec 32} (h : AtLoop a s t pc pid xs)
    (entry : Entry s f a) (w : ToolsTrace.PutBlock t u next x v)
    (addr : (stackPtr t).toNat + 64 ≤ x.toNat ∧ x.toNat ≤ (stackPtr t).toNat + 68) :
    AtLoop a s u next pid xs ∧ Changed t.external u.external (SpanAt x 4) := by
  have lim := h.space entry
  have size : xs.length ≤ 16256 := h.bound
  unfold StackRoom at lim
  have delta : Changed t.external u.external (SpanAt x 4) := by
    rw [w.mem]; exact change _ _ _ (by omega)
  have modif : Changed t.external u.external (scratch t xs) :=
    delta.widen (by unfold SpanAt scratch; intros; omega)
  exact ⟨h.move entry w.ready w.rip modif (congrFun w.regs 4) (congrFun w.regs 5)
    (congrFun w.regs 14) (congrFun w.regs 12) (congrFun w.regs 15)
    (by rw [w.regs,h.count]) h.bound (h.retain modif),delta⟩

private theorem setup (h : AtLoop a s t 0x1c90 pid xs) (entry : Entry s f a) :
    ∃ u, ProcessTools.Path ProcessTools.OffGate t u ∧ AtLoop a s u 0x1c9d pid xs ∧ Resident u.external (gpr u 12) (le32 2) := by
  obtain ⟨b,pb,b4,b5,b14,b12,b15,b3,fd⟩ := pollDescriptor h.site (h.readable entry)
  have hb := h.go entry pb b4 b5 b14 b12 b15 b3
  have raw : dword b 0 = 2 := by rw [dword,fd,h.fd]; rfl
  have lo := hb.pollAddr entry
  have space := hb.space entry
  unfold StackRoom at space
  obtain ⟨c,w⟩ := store1c93 hb.site (hb.buf.image.write (.inr (by omega)))
  obtain ⟨hc,_⟩ := afterStore hb entry w (by omega)
  have bytes : Resident c.external (gpr b 5 + (-128#64)) (le32 2) := by
    refine Binary.PutBlock.bytes w.toPutBlock (raw := le32 2) (by decide) rfl ?_
    rw [raw]
    intro i lt
    change i < 4 at lt
    match i with
    | 0 | 1 | 2 | 3 => rfl
    | _+4 => omega
  have high : (gpr c 5 + (-124#64)).toNat = (stackPtr c).toNat + 68 := by
    have room := hc.space entry
    unfold StackRoom at room
    rw [hc.bp,BitVec.add_assoc]
    change (bump (stackPtr c) 68).toNat = _
    exact bump_nat _ _ (by omega)
  have sp : (stackPtr c).toNat = (stackPtr b).toNat :=
    congrArg BitVec.toNat (show stackPtr c = stackPtr b from congrFun w.regs 4)
  obtain ⟨u,q⟩ := store1c96 hc.site (hc.buf.image.write (.inr (by omega)))
  obtain ⟨hu,delta⟩ := afterStore hc entry q (by omega)
  refine ⟨u,pumpRoute ((w.path pb).join (q.path hc.site.tracked)),hu,?_⟩
  rw [q.regs,w.regs,hb.poll]
  have n : (le32 2).length = 4 := rfl
  exact delta.bytes bytes (by omega) (by unfold SpanAt; intros; omega)

structure Polling (a : Tools.Action) (s t : CPU) (pid : Int) (xs : Bytes) : Prop
    extends AtLoop a s t 0x1cb1 pid xs where
  nr : gpr t 0 = 30
  ptr : gpr t 7 = gpr t 12
  one : gpr t 6 = 1
  bytes : Resident t.external (gpr t 7) (le32 2)

theorem pollStart (h : AtLoop a s t 0x1c90 pid xs) (entry : Entry s f a) :
    ∃ u, ProcessTools.Path ProcessTools.OffGate t u ∧ Polling a s u pid xs := by
  obtain ⟨b,route,hb,bytes⟩ := setup h entry
  obtain ⟨u,go,u4,u5,u14,u12,u15,u3,nr,ptr,one,_⟩ := pollArgs hb.site
  refine ⟨u,route.join (pumpRoute go.route),hb.go entry go u4 u5 u14 u12 u15 u3,nr,ptr.trans u12.symm,one,?_⟩
  rw [go.mem,ptr]
  exact bytes

theorem Polling.span (h : Polling a s t pid xs) :
    destinations t = SpanAt (gpr t 7) 8 := by
  funext j
  rw [destinations,h.nr,h.one]
  rfl

theorem Polling.requests (h : Polling a s t pid xs) (entry : Entry s f a) :
    Request t 0x1cb1 ∧ PumpCall t ∧ (∀ j, destinations t j → scratch t xs j) := by
  have addr : (gpr t 7).toNat = (stackPtr t).toNat + 64 := by
    rw [h.ptr,h.poll,h.toAtLoop.pollAddr entry]
  have lim := h.toAtLoop.space entry
  unfold StackRoom at lim
  have size : xs.length ≤ 16256 := h.bound
  refine ⟨⟨h.ready,h.buf.image,h.ip,by decide,by rw [h.nr]; decide,?_,?_⟩,
    ⟨by rw [h.nr]; decide,?_,fun _ => ⟨h.one,h.bytes,.inr (by omega)⟩⟩,?_⟩
  · intro bad
    rw [h.nr] at bad
    exact False.elim ((by decide : ¬ ((30#64) = 0 ∨ (30#64) = 1)) bad)
  · intro j hit
    rw [h.span,SpanAt] at hit
    exact .inr (by omega)
  · intro bad
    rw [h.nr] at bad
    exact False.elim ((by decide : ¬ ((30#64) = 0 ∨ (30#64) = 5)) bad)
  · rw [h.span]
    unfold SpanAt scratch
    intros
    omega

variable {i j : Nat} {stop : Prop} {live : Live} {es : List ResultIO.Event}
open Kernel.Spec.Guarantees.ProcessView (BytesAt)

def Polled (r : KernelRun) (e : ResultIO.Event) : Prop :=
  e.nr r = 30 ∧ e.buf r = 1 ∧ BytesAt (r.state e.issue) 1 (e.fd r) (le32 2)

theorem runPoll (session : PumpSession r k n i f a live stop)
    (entry : Entry s f a) (before : PumpPrefix r k es)
    (now : live es j t) (h : AtLoop a s t 0x1c90 pid xs) :
    stop ∨ ∃ p l u, j < l ∧ live (es ++ [p]) l u ∧ AtLoop a s u 0x1cb9 pid xs ∧ Polled r p := by
  obtain ⟨b,path,hb⟩ := pollStart h entry
  rcases session.route now path with done | ⟨m,jm,here⟩
  · exact .inl done
  obtain ⟨req,guard,safe⟩ := hb.requests entry
  rcases session.resume here req guard (fun _ => before) with done | ⟨p,c,mp,seen,ret,after⟩
  · exact .inl done
  have hc : AtLoop a s c 0x1cb3 pid xs := hb.toAtLoop.returned entry ret safe
  obtain ⟨u,go,u4,u5,u14,u12,u15,u3⟩ := continueDrain hc.site
  rcases session.route after (pumpRoute go.route) with done | ⟨l,pl,last⟩
  · exact .inl done
  have rdi : (r.state p.issue).cpu.GPR[7] = gpr b 7 := (ret.before.equal.regs.gpr 7).symm
  have rsi : (r.state p.issue).cpu.GPR[6] = gpr b 6 := (ret.before.equal.regs.gpr 6).symm
  have order := ret.next.order
  refine .inr ⟨p,l,u,by omega,last,hc.go entry go u4 u5 u14 u12 u15 u3,?_,?_,?_⟩
  · rw [ResultIO.Event.nr,ret.before.rax,hb.nr]; rfl
  · rw [ResultIO.Event.buf,rsi,hb.one]; rfl
  · rw [ResultIO.Event.fd,rdi]
    exact (ProcessTools.buffer_iff (s := {b with GPR := (r.state p.issue).cpu.GPR})
      (a := gpr b 7) (bs := le32 2) ret.before.project (session.maps seen) (guard.poll hb.nr).2.2).mp hb.bytes

end JobChannel.HTTPS.Agent.ProcessResults.Run.DrainLoop

import Harness.Proofs.BootInductReleaseSend

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

namespace JobChannel.HTTPS.Agent.BootInduct.Send
open Harness.Spec.Runtime Kernel.Spec.Platform
open X86.Machine X86Proofs JobChannel.Startup JobChannel.Gate
open Controller Controller.Writing Controller.Dispatch JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open Core (CPU)
open scoped JobChannel.Controller.Slot2
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

def header (ed : Edition) :=
  (Harness.Frame.request (Harness.request (Controller.owner ed) [])).header

structure Header (s a z : CPU) (ed : Edition) : Prop where
  route : Travel s a
  entry : a.RIP = pcAt 0xb00
  fd : dword a 7 = BitVec.ofNat 32 Harness.Pipe.request.fd
  outside : CoreTransfer.Caller a
  steps : Path a z 16
  call : CoreTransfer.Trap .request z headerAddr (header ed)
  rcx : gpr z 1 = 32
  transfer : ∀ rs, Runs a .request headerAddr a [] (header ed) rs
    (Harness.transfer (header ed) (rs.map Signal.outcome))

def SuccessAt (s : CPU) (ed : Edition) : Prop :=
  let cfg := Controller.owner ed
  ∃ r x d raw z u, WriteTrace s (Harness.request cfg []) (Slot2.allAtOnce cfg) r x d raw z ∧
    d ++ z.sent = (Harness.Frame.request (Harness.request cfg [])).bytes ∧
    z.pending ++ raw = [] ∧ z.unused = [] ∧ z.returned = true ∧
    Cursor Controller.sendCode z.state u 0x12c ∧ Advanced (Built.image ed) s u 0x12c []

variable {s a z : CPU} {ed : Edition} {r : KernelRun} {k n : Nat}

theorem successAt (atSend : AtSend (Built.image ed) s [] (Harness.request (Controller.owner ed) [])) :
    SuccessAt s ed := by
  have file := Built.file ed
  obtain ⟨r,x,d,raw,z,trace⟩ := Slot2.writes file.code atSend Slot2.headerSpan
    (Slot2.bodySpan atSend.buf.size) (Slot2.allAtOnce (Controller.owner ed))
  have result := trace.correct file.code atSend
  rw [Slot2.entire file] at result
  obtain ⟨returned,u,tail,advance⟩ := result.endState
  exact ⟨_,_,_,_,_,u,trace,result.sent,result.pending,List.map_eq_nil_iff.mp result.rest,
    returned,tail,advance⟩

private theorem prefixOf {limit : Bytes} {ch : Harness.Traffic.Channel} (h : Within limit ch) :
    produced ch <+: limit := by
  obtain ⟨_,ready,le⟩ := h
  rw [produced,ready.total]
  exact le

theorem pinned_header (image : r.world.elfController = Built.image ed) (k : Nat) :
    ∃ m s a z, Gate.Steps (Core.start r k ed) s m ∧ Header s a z ed ∧ SuccessAt s ed ∧
      ∀ n, Core.Projected r k n ed m → Core.Emits r k n (Controller.owner ed) := by
  obtain ⟨p,s,main,send,m,run⟩ :=
    (Slot2.ready Core.home (Core.seed r k) (Built.file ed)).toSend
  obtain ⟨a,_,go,entry,reg⟩ := invoke_rcx (Built.text ed) send.ready send.shift
  obtain ⟨z,steps,call,rcx⟩ := trap_rcx (Built.text ed) entry reg
  refine ⟨m,s,a,z,by rw [Core.start,image]; exact run,
    ⟨go,entry.call.rip,entry.args.fd,entry.caller,steps,call,rcx,fun rs => (entry.checked rs).plain⟩,successAt send.ready,?_⟩
  rintro n ⟨cpu,schedule,last,path,shadow⟩
  rw [Core.start,image] at path
  obtain rfl := fixedSteps run path
  have first := Slot2.firstSending main send
  have bound := turnLoop (Slot2.controllerCode ed)
    (Parsing.rejectsMalformed (Built.parser ed) (Built.utf ed)) p last
    Harness.requestAllowance (Budget.initial first.requestSize) first
    (syncedInitial (Pipes.sent r k n .reply) (Pipes.sent r k n .result) schedule) shadow.trace
  have same := shadow.cover (Core.initial r k n schedule)
  have left : produced last.request = Pipes.sent r k n .request := same .request
  have right : produced last.command = Pipes.sent r k n .command := same .command
  simp only [PlanBound,List.nil_append] at bound
  constructor
  · rw [←left]
    exact prefixOf bound.request
  · rw [←right]
    exact prefixOf bound.command

end JobChannel.HTTPS.Agent.BootInduct.Send

import Harness.Proofs.BootInductTrace
import Harness.Proofs.BootInductReleaseDelivery
import Harness.Proofs.WitnessSessionLanding

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

namespace JobChannel.HTTPS.Agent.BootInduct.Send
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open Controller Controller.Writing
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

section
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t : X86.State σ}
variable {img : ByteArray} {ed : Edition} {data : Bytes}
variable [DataModel σ] [Separate σ]

variable [StackModel σ] [UniqueCells σ]

theorem invoke_rcx (f : Text img ed) (p : AtSend img s [] data) (cx : gpr s 1 = 32) :
    ∃ a t, Travel s a ∧ Controller.Invocation img t a 0xee 0xf3 [] .request headerAddr
      (Harness.Frame.request data).header ∧ gpr a 1 = 32 := by
  obtain ⟨t,a,call,kept⟩ := offerHeaderRCX f p.point p.high p.addr p.head
  exact ⟨a,t,(Travel.path call.setup.route).join
    (Travel.step call.setup.rip call.invocation.call.step),call.invocation,kept.trans cx⟩

omit [UniqueCells σ] [Separate σ] in
private theorem prepare_rcx (h : CoreTransfer.Here s 1) :
    ∃ t, Path s t 7 ∧ gpr t 1 = gpr s 1 := by
  obtain ⟨j,ej⟩ := setBP h
  obtain ⟨k,ek⟩ := remaining ej.atNext
  obtain ⟨l,el⟩ := saveFd ek.atNext
  obtain ⟨m,em⟩ := cleanFd el.atNext
  obtain ⟨n,en⟩ := direction em.atNext
  obtain ⟨q,eq⟩ := reset en.atNext
  obtain ⟨t,et⟩ := enterLoop eq.atNext
  have path := ((((((ej.seg.append ek.seg).append el.seg).append em.seg).append en.seg).append
    eq.seg).append et.seg)
  exact ⟨t,path.steps,path.frame 1 (by decide)⟩

omit [StackModel σ] [UniqueCells σ] [Separate σ] [DataModel σ] in
private theorem fixed_path {m : Nat} {u : X86.State σ} (p : Path s t m) (q : Path s u m) :
    t = u := by
  induction p generalizing u with
  | nil => cases q; rfl
  | cons step _ ih =>
    cases q with
    | cons step' tail => exact ih (deterministic step'.step step.step ▸ tail)

omit [Separate σ] in
theorem trap_rcx (f : Text img ed) (h : Controller.Invocation img t s 0xee 0xf3 []
    .request headerAddr (Harness.Frame.request data).header) (cx : gpr s 1 = 32) :
    ∃ z, Path s z 16 ∧ Trap .request z headerAddr (Harness.Frame.request data).header ∧
      gpr z 1 = 32 := by
  have site : CoreTransfer.Here s 0 := from_image h.enter.image h.enter.mapped f.transfer
    h.enter.ready h.enter.rip h.enter.wide
  have space := transferRoom h.enter (by decide)
  obtain ⟨u,one,ready,_,keep,_⟩ := spill site space
  obtain ⟨v,path,same⟩ := prepare_rcx ready
  obtain ⟨a,first,head,_,regs,_⟩ := CoreTransfer.enter site space h.args
  have eq : v = a := fixed_path (.cons one path) first
  obtain ⟨z,second,trap⟩ := ask head regs h.args.small (by exact (by decide : ¬ 5 = 0) ∘
    (fun e => congrArg List.length e))
  exact ⟨z,first.append second.steps,trap,(second.frame 1 (by decide)).trans
    ((eq ▸ same : gpr a 1 = gpr u 1).trans ((keep 1 (by decide)).trans cx))⟩
end

end JobChannel.HTTPS.Agent.BootInduct.Send

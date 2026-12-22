import Harness.Proofs.WorkRename.Buffer
import Harness.Proofs.WorkRename.Guard
import Harness.Proofs.WorkRename.Trap
import Harness.Proofs.WorkRename.Receipt
import Harness.Proofs.WorkRename.GuardedSpec

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 1200000

namespace JobChannel.HTTPS.Agent.WorkRename
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared ProcessResults Harness.Spec.Headline Harness.Spec.Runtime
open _root_.JobChannel.Harness
open Harness.Proofs.ProcessWorkspace (Paths)
open Kernel.Spec.Guarantees.ProcessView (Call)

variable {r : KernelRun} {k n i j : Nat} {a : Tools.Action} {f : Frame} {q : Tools.Path}
  {s t : CPU}

theorem issue (entry : Entry s f a) (tool : a.tool = .rename) :
    ∃ t q, Issue s t a q := by
  obtain ⟨q,second,len,len'⟩ := destination entry.prepared tool
  have high := entry.space.2
  obtain ⟨t,trap⟩ := compiledRename entry.ready (by rw [entry.ip,tool]; rfl)
    entry.buf.image entry.low (by omega)
  exact ⟨t,q,trap,second,len,len'⟩

theorem Issue.route (h : Issue s t a q) : ProcessResults.Route s t := by
  obtain ⟨b,c,path,push,body⟩ := h.trap.path
  exact (ProcessResults.Route.ofLocal path.route).join (.cons push.trace (.ofLocal body.path))

theorem Issue.guarded (h : Issue s t a q) :
    ProcessTools.Path ProcessTools.OffGate s t ∧ ProcessTools.OffGate t :=
  guards.1 h.trap

theorem Issue.empty (h : Issue s t a q) (x : Nat) : ¬ destinations t x := by
  unfold destinations
  rw [h.trap.nr]
  exact id

theorem Issue.request (h : Issue s t a q) (entry : Entry s f a) : Request t 0x225d := by
  refine ⟨h.trap.ready,h.trap.frame.live entry.buf.image,h.trap.ip,by decide,?_,?_,?_⟩
  · rw [h.trap.nr]; decide
  · rw [h.trap.nr]; simp
  · exact fun x bad => False.elim (h.empty x bad)

theorem Issue.resident {u : CPU} (h : Issue s t a q) (entry : Entry s f a)
    (frame : Changed s.external u.external (Spills s 2)) :
    Resident u.external 0x10002c0d0 (ToolsArgs.outputs a).first ∧
    Resident u.external 0x100040220 (ToolsArgs.outputs a).second := by
  have lo := entry.low
  have first := h.short
  have second := h.short'
  have src : (0x10002c0d0 : Word).toNat = 0x10002c0d0 := rfl
  have dst : (0x100040220 : Word).toNat = 0x100040220 := rfl
  exact ⟨frame.bytes entry.first (by omega) (by unfold Spills; intros; omega),
    frame.bytes entry.second (by omega) (by unfold Spills; intros; omega)⟩

theorem Issue.arguments (h : Issue s t a q) (entry : Entry s f a)
    (paths : Paths r k n) (here : ProcessTools.Sample r j 1 t)
    (accepted : ToolIO.Accepted r k j i f a) (call : Call large r.state 1 j)
    (hi : j < k+n) : ToolIO.Arguments (r.state j) 1 (op a q) := by
  obtain ⟨src,dst⟩ := h.resident entry h.trap.frame
  have first := h.short
  have second := h.short'
  have srcAddr : (0x10002c0d0 : Word).toNat = 0x10002c0d0 := rfl
  have dstAddr : (0x100040220 : Word).toNat = 0x100040220 := rfl
  have di : (r.state j).cpu.GPR[7] = gpr t 7 := (here.equal.regs.gpr 7).symm
  have si : (r.state j).cpu.GPR[6] = gpr t 6 := (here.equal.regs.gpr 6).symm
  refine ⟨by rw [here.rax,h.trap.nr]; rfl,?_,?_⟩
  · rw [di,h.trap.src]
    exact paths.first accepted call hi ((sampleBuffer (a := 0x10002c0d0)
      (bs := (ToolsArgs.outputs a).first) here (.inl (by omega))).mp src)
  · rw [si,h.trap.dst]
    exact paths.second accepted call hi h.second ((sampleBuffer (a := 0x100040220)
      (bs := (ToolsArgs.outputs a).second) here (.inl (by omega))).mp dst)

end JobChannel.HTTPS.Agent.WorkRename

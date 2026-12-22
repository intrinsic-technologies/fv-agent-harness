import Harness.Proofs.Controller.AddConstant
import Harness.Proofs.Controller.Variant

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace JobChannel.Controller
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u : X86.State σ}

variable {img : ByteArray} {code : Region} {i j n k lo hi pos : Nat}
  {origin a b root : X86.State σ} {x y v : Word} {d data raw : Bytes} {vs : List Word}
variable {ed : Edition}
variable [DataModel σ] [StackModel σ] [Separate σ] {cfg : Harness.Config}

theorem initial (f : Text img ed) (p : FrameAt img s 0x45 2 vs)
    (c : Prompt s ed cfg) (buf : Buffer s []) :
    ∃ t, FrameAt img t 0x56 2 vs ∧ Compiled.Sequence s t ∧ stackPtr t = stackPtr s ∧
      gpr t 5 = gpr s 5 ∧ Binary.Change s t usedAddr.toNat (stackPtr s).toNat ∧
      Buffer t cfg.start ∧ gpr t 0 = 1 := by
  obtain ⟨a,pa,ea⟩ := at45 (Compiled.start (p.site f.first))
  have aSp : stackPtr a = stackPtr s := by change gpr a 4 = _; rw [ea]; rfl
  have aAt := p.move pa aSp
  obtain ⟨b,pb,eb⟩ := at4c (Compiled.start (aAt.site f.size))
  have bSp : stackPtr b = stackPtr a := by change gpr b 4 = _; rw [eb]; rfl
  have bAt := aAt.move pb bSp
  have eq := pb.mem.trans pa.mem
  have change := Binary.Change.still (lo := usedAddr.toNat) (hi := (stackPtr s).toNat) eq
  have block : Buffer b [] :=
    buf.later (Binary.Change.still (lo := floor) (hi := floor) eq) (by decide) (by decide)
  have prompt := c.later change (by decide)
  have src : gpr b 7 = initialAddr := by rw [eb,ea]; rfl
  have len : dword b 6 = word32 cfg.start.length := by
    rw [dword,eb,c.firstLen]
    exact shrink32 (i := ed.length) (by cases ed <;> dsimp only [Edition.length] <;> decide)
  have fit : ([] : Bytes).length+cfg.start.length ≤ maxRequest := by
    have := c.fits
    simp only [List.length_nil]; omega
  obtain ⟨u,pu,call⟩ := invoke51 f.before bAt
  obtain ⟨t,run,steps⟩ := addConstantChecked f.add bAt (by decide) pu call block src len
    (by decide) prompt.first prompt.below.1 fit
  have ret := run.delta
  rw [bSp,aSp] at ret
  exact ⟨t,run.point,(pa.sequence.join pb.sequence).join (steps (by kernel_rfl)),
    run.sp.trans (bSp.trans aSp),by rw [run.saved 5 (by decide),eb,ea]; rfl,
    change.then ret,run.arg,run.value⟩

end JobChannel.Controller

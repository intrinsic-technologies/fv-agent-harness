import Harness.Proofs.Controller.FirstBranch
import Harness.Proofs.Controller.SuffixSites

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

theorem suffix (f : Text img ed) (p : FrameAt img s 0x88 2 vs)
    (c : Prompt s ed cfg) (buf : Buffer s d)
    (fit : d.length+cfg.last.length ≤ maxRequest) :
    ∃ t, FrameAt img t 0xa0 2 vs ∧ Compiled.Sequence s t ∧ stackPtr t = stackPtr s ∧
      Binary.Change s t usedAddr.toNat (stackPtr s).toNat ∧
      Buffer t (d ++ cfg.last) ∧ gpr t 0 = 1 ∧ gpr t 15 = word d.length ∧
      gpr t 3 = gpr s 3 ∧ gpr t 5 = gpr s 5 := by
  obtain ⟨a,pa,ea⟩ := at88 (Compiled.start (p.site f.before)) buf.read
  have pos : d.length < 2^32 := by unfold maxRequest at fit; omega
  rw [buf.used,widen32 pos] at ea
  have aSp : stackPtr a = stackPtr s := by change gpr a 4 = _; rw [ea]; rfl
  have aAt := p.move pa aSp
  obtain ⟨b,pb,eb⟩ := at8f (Compiled.start (aAt.site f.addr))
  have bSp : stackPtr b = stackPtr a := by change gpr b 4 = _; rw [eb]; rfl
  have bAt := aAt.move pb bSp
  obtain ⟨r,pr,er⟩ := at96 (Compiled.start (bAt.site f.send))
  have rSp : stackPtr r = stackPtr b := by change gpr r 4 = _; rw [er]; rfl
  have rAt := bAt.move pr rSp
  have eq := pr.mem.trans (pb.mem.trans pa.mem)
  have ch := Binary.Change.still (lo := usedAddr.toNat) (hi := (stackPtr s).toNat) eq
  have before := buf.later (Binary.Change.still (lo := floor) (hi := floor) eq) (by decide) (by decide)
  have prompt := c.later ch (by decide)
  have src : gpr r 7 = ed.suffix := by rw [er,eb]; rfl
  have len : dword r 6 = word32 cfg.last.length := by rw [dword,er,c.lastLen]; rfl
  obtain ⟨u,pu,call⟩ := invoke9b f.send rAt
  obtain ⟨t,run,steps⟩ := addConstantChecked f.add rAt (by decide) pu call before src len
    (by cases ed <;> dsimp only [Edition.suffix] <;> decide) prompt.last prompt.below.2 fit
  have same := rSp.trans (bSp.trans aSp)
  have ret := run.delta
  rw [same] at ret
  refine ⟨t,run.point,((pa.sequence.join pb.sequence).join pr.sequence).join
    (steps (by kernel_rfl)),run.sp.trans same,ch.then ret,
    run.arg,run.value,?_,?_,?_⟩
  · rw [run.saved 15 (by decide),er,eb,ea]; rfl
  · rw [run.saved 3 (by decide),er,eb,ea]; rfl
  · rw [run.saved 5 (by decide),er,eb,ea]; rfl

omit [StackModel σ] [Separate σ] in
theorem readyToSend (file : sendCode.found img) (p : FrameAt img s 0xa0 2 vs)
    (value : gpr s 0 = 1) (buf : Buffer s d) :
    ∃ t, FrameAt img t 0xab 2 vs ∧ Compiled.Cursor sendCode s t 0xab ∧ stackPtr t = stackPtr s ∧
      gpr t = setReg (gpr s) 14 (word d.length) := by
  obtain ⟨a,pa,ea,zero⟩ := ata0 (Compiled.start (p.site file))
  obtain ⟨b,pb,eb⟩ := ata2 pa
  rw [zero,dword,value,ite_eq_right (by decide)] at pb
  obtain ⟨t,pt,et⟩ := ata4 (Compiled.start pb.toSite)
    ((Binary.Change.still (lo := 0) (hi := 0) pb.mem).read buf.read)
  have positive := buf.size
  unfold maxRequest at positive
  rw [eb,ea,pb.mem,buf.used,widen32 (by omega)] at et
  have sp : stackPtr t = stackPtr s := by change gpr t 4 = _; rw [et]; rfl
  exact ⟨t,p.move (pb.join pt) sp,pb.join pt,sp,et⟩

end JobChannel.Controller

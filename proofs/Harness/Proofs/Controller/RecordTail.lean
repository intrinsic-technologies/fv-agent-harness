import Harness.Proofs.Controller.RecordRestore
import Harness.Proofs.Controller.RecordCheck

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

namespace Writing
variable {img : ByteArray} {code : Region} {i j n k lo hi pos : Nat}
  {origin a b root : X86.State σ} {x y v sp fp : Word} {d data raw : Bytes} {vs : List Word}
variable [DataModel σ] {ed : Edition} {level off len count tag slot yes no : Nat}
  {tail body token pre left right : Bytes} {mode : Bool} {ch : UInt8}
  {item : Harness.Item} {items : List Harness.Item} {call : Harness.Call}
  {keys : List Bytes} {cfg : Harness.Config}
variable {idx seen size : Nat} {tool : Harness.Tool} {out gap : Bytes} {l : Label}

variable [StackModel σ]

theorem tailJump (p : FrameAt img s 0x8a0 0 (savedMain origin [pcAt j])) (space : Storage s)
    (f : (recordCode ed).found img) (top : stackPtr s = recordSP+8) :
    ∃ t, FrameAt img t 0x460 1 [pcAt j] ∧ CheckedTravel s t ∧ t.external = s.external ∧
      stackPtr t = driveSP-8 ∧ Fixed origin t ∧ gpr t 7 = gpr s 7 ∧ gpr t 6 = gpr s 6 := by
  obtain ⟨a,pa,wa⟩ := restore8a0 f p
  obtain ⟨b,pb,wb⟩ := restore8a1 f pa
  obtain ⟨c,pc,wc⟩ := restore8a3 f pb
  obtain ⟨d,pd,wd⟩ := restore8a5 f pc
  obtain ⟨e,pe,we⟩ := restore8a7 f pd
  obtain ⟨g,pg,wg⟩ := restore8a9 f pe
  obtain ⟨t,pt,et⟩ := at8aa (Compiled.start (pg.site f))
  have path : CheckedTravel s t :=
    ((((((CheckedTravel.step p.rip wa.checked).join (.step pa.rip wb.checked)).join
      (.step pb.rip wc.checked)).join (.step pc.rip wd.checked)).join (.step pd.rip we.checked)).join
      (.step pe.rip wg.checked)).join (.path pt.encoded)
  have same : t.external = s.external := by
    rw [pt.mem,wg.mem,we.mem,wd.mem,wc.mem,wb.mem,wa.mem]
  have gsp : stackPtr g = driveSP-8 := by
    rw [wg.rsp,we.rsp,wd.rsp,wc.rsp,wb.rsp,wa.rsp,top]; rfl
  have sp : stackPtr t = stackPtr g := by change gpr t 4 = _; rw [et]; rfl
  have next := pg.move pt sp
  have room := (space.move (Binary.Change.still (lo := 0) (hi := 0) same)).stack
  have bank : Bank t 1 [pcAt j] :=
    ⟨by rw [sp,gsp]; exact room.lower _ _ (by decide) (by decide),next.bank.used⟩
  refine ⟨t,⟨next.toPlaced,bank⟩,path,same,sp.trans gsp,six ?_ ?_ ?_ ?_ ?_ ?_,?_,?_⟩
  · rw [et,wg.keep 3 (by decide),we.keep 3 (by decide),
      wd.keep 3 (by decide),wc.keep 3 (by decide),wb.keep 3 (by decide),wa.set]
  · rw [et,wg.keep 12 (by decide),we.keep 12 (by decide),
      wd.keep 12 (by decide),wc.keep 12 (by decide),wb.set]
  · rw [et,wg.keep 13 (by decide),we.keep 13 (by decide),
      wd.keep 13 (by decide),wc.set]
  · rw [et,wg.keep 14 (by decide),we.keep 14 (by decide),wd.set]
  · rw [et,wg.keep 15 (by decide),we.set]
  · rw [et,wg.set]
  · rw [et,wg.keep 7 (by decide),we.keep 7 (by decide),
      wd.keep 7 (by decide),wc.keep 7 (by decide),wb.keep 7 (by decide),wa.keep 7 (by decide)]
  · rw [et,wg.keep 6 (by decide),we.keep 6 (by decide),
      wd.keep 6 (by decide),wc.keep 6 (by decide),wb.keep 6 (by decide),wa.keep 6 (by decide)]

end Writing

end JobChannel.Controller

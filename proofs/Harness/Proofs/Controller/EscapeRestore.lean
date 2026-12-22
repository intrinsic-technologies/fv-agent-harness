import Harness.Proofs.Controller.DriveRestore
import Harness.Proofs.Controller.EscapeStack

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

variable [StackModel σ]

theorem restoreEscape (p : FrameAt img s 0xc49 0 (savedMain origin [pcAt j]))
    (f : (escapeCode ed).found img) (top : stackPtr s = escapeSP+8)
    (val : gpr s 0 = v) (low : (pcAt j).toNat < 0x100100000) :
    ∃ t, Closed img origin s t j recordSP v := by
  obtain ⟨a,pa,wa⟩ := restorec49 f p
  obtain ⟨b,pb,wb⟩ := restorec4a f pa
  obtain ⟨c,pc,wc⟩ := restorec4c f pb
  obtain ⟨d,pd,wd⟩ := restorec4e f pc
  obtain ⟨e,pe,we⟩ := restorec50 f pd
  obtain ⟨g,pg,wg⟩ := restorec52 f pe
  obtain ⟨t,wt,ret⟩ := returnc53 f pg (Nat.lt_of_lt_of_le (low) pg.wide)
  have path : Compiled.incoming (pcAt j) = 0 → CheckedTravel s t := fun dead =>
    (((((((CheckedTravel.step p.rip wa.checked).join
      (.step pa.rip wb.checked)).join
      (.step pb.rip wc.checked)).join
      (.step pc.rip wd.checked)).join
      (.step pd.rip we.checked)).join
      (.step pe.rip wg.checked)).join
      (.step pg.rip (wt.checked (by rw [ret]; exact dead))))
  have same : t.external = s.external := by
    rw [wt.mem,wg.mem,we.mem,wd.mem,wc.mem,wb.mem,wa.mem]
  have sp : stackPtr t = recordSP := by
    rw [wt.rsp,wg.rsp,we.rsp,wd.rsp,wc.rsp,wb.rsp,wa.rsp,top]
    rfl
  refine ⟨t,pg.toPlaced.same wt.mem wt.ready ret,path,same,sp,six ?_ ?_ ?_ ?_ ?_ ?_,?_⟩
  · rw [wt.keep 3 (by decide),wg.keep 3 (by decide),we.keep 3 (by decide),wd.keep 3 (by decide),
      wc.keep 3 (by decide),wb.keep 3 (by decide),wa.set]
  · rw [wt.keep 12 (by decide),wg.keep 12 (by decide),we.keep 12 (by decide),wd.keep 12 (by decide),
      wc.keep 12 (by decide),wb.set]
  · rw [wt.keep 13 (by decide),wg.keep 13 (by decide),we.keep 13 (by decide),wd.keep 13 (by decide),
      wc.set]
  · rw [wt.keep 14 (by decide),wg.keep 14 (by decide),we.keep 14 (by decide),wd.set]
  · rw [wt.keep 15 (by decide),wg.keep 15 (by decide),we.set]
  · rw [wt.keep 5 (by decide),wg.set]
  · rw [wt.keep 0 (by decide),wg.keep 0 (by decide),we.keep 0 (by decide),wd.keep 0 (by decide),
      wc.keep 0 (by decide),wb.keep 0 (by decide),wa.keep 0 (by decide),val]

end Writing

end JobChannel.Controller

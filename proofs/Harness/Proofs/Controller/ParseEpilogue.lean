import Harness.Proofs.Controller.ParseHeader
import Harness.Proofs.Controller.ParseRun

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

namespace Parsing
variable {img : ByteArray} {code : Region} {i j n k lo hi pos : Nat}
  {origin a b root : X86.State σ} {x y v : Word} {d data raw : Bytes} {vs : List Word}
variable [DataModel σ] {cnt size calls idx seen off : Nat}
  {ch tag : UInt8} {name body rest : Bytes} {keys olds : List Bytes}
  {item : Harness.Item} {batch todo : List Harness.Item} {call : Harness.Call}

structure Returned (img : ByteArray) (s t : X86.State σ) (v : Word) : Prop where
  point : Placed img t 0x1c6
  sp : stackPtr t = driveSP
  result : gpr t 0 = v
  rbx : gpr t 3 = gpr s 3
  r12 : gpr t 12 = gpr s 12
  r13 : gpr t 13 = gpr s 13
  r14 : gpr t 14 = gpr s 14
  r15 : gpr t 15 = gpr s 15
  rbp : gpr t 5 = gpr s 5

variable [StackModel σ]

theorem epilogue (p : FrameAt img s 0x827 0 (saved origin)) (f : parseCode.found img)
    (top : stackPtr s = savedSP) (val : gpr s 0 = v) :
    ∃ t, CheckedRun s t ∧ t.external = s.external ∧ Returned img origin t v := by
  unfold saved at p
  obtain ⟨a,pa,wa⟩ := restore827 f p
  obtain ⟨b,pb,wb⟩ := restore828 f pa
  obtain ⟨c,pc,wc⟩ := restore82a f pb
  obtain ⟨d,pd,wd⟩ := restore82c f pc
  obtain ⟨e,pe,we⟩ := restore82e f pd
  obtain ⟨g,pg,wg⟩ := restore830 f pe
  obtain ⟨t,wt,ret⟩ := return831 f pg (Nat.lt_of_lt_of_le (by decide) pg.wide)
  have path : CheckedRun s t :=
    (((((((CheckedRun.single p.rip wa.checked).join
      (.single pa.rip wb.checked)).join
      (.single pb.rip wc.checked)).join
      (.single pc.rip wd.checked)).join
      (.single pd.rip we.checked)).join
      (.single pe.rip wg.checked)).join
      (.single pg.rip (wt.checked (by rw [ret]; kernel_rfl))))
  have same : t.external = s.external := by
    rw [wt.mem,wg.mem,we.mem,wd.mem,wc.mem,wb.mem,wa.mem]
  have sp : stackPtr t = driveSP := by
    rw [wt.rsp,wg.rsp,we.rsp,wd.rsp,wc.rsp,wb.rsp,wa.rsp,top]
    rfl
  refine ⟨t,path,same,pg.toPlaced.same wt.mem wt.ready ret,sp,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [wt.keep 0 (by decide),wg.keep 0 (by decide),we.keep 0 (by decide),wd.keep 0 (by decide),
      wc.keep 0 (by decide),wb.keep 0 (by decide),wa.keep 0 (by decide),val]
  · rw [wt.keep 3 (by decide),wg.keep 3 (by decide),we.keep 3 (by decide),wd.keep 3 (by decide),
      wc.keep 3 (by decide),wb.keep 3 (by decide),wa.set]
  · rw [wt.keep 12 (by decide),wg.keep 12 (by decide),we.keep 12 (by decide),wd.keep 12 (by decide),
      wc.keep 12 (by decide),wb.set]
  · rw [wt.keep 13 (by decide),wg.keep 13 (by decide),we.keep 13 (by decide),wd.keep 13 (by decide),
      wc.set]
  · rw [wt.keep 14 (by decide),wg.keep 14 (by decide),we.keep 14 (by decide),wd.set]
  · rw [wt.keep 15 (by decide),wg.keep 15 (by decide),we.set]
  · rw [wt.keep 5 (by decide),wg.set]

end Parsing

end JobChannel.Controller

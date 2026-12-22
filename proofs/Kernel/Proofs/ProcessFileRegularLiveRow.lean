import Kernel.Proofs.ProcessFileRegularLiveFrame
import Kernel.Proofs.ProcessFileRegularClose
import Kernel.Proofs.ProcessFileRegularDup

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.Regular
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.Checked.Execution
open SlotModel.SysSeek (ReadByte rowRead onReads)
open SlotModel.DwordCompare.Write (position)
open SlotModel.FsRecovery.Close (Room Survivors)
open SlotModel.FsRun.Dup2 (toDup2Entry room96)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

theorem handlerOfLive {select : Nat → Prop} (occ : AtUser Occupied)
    (row : CallRow LiveTables select) : Handler select := by
  intro w e sig b j i n ip l ent call nr cov next old
  exact (row ent call nr cov next old.live).tables (occ ent.start.boot cov next.user)

theorem faultOfLive (occ : AtUser Occupied) (row : TrapRow LiveTables) : Fault := by
  intro w e sig b j i l ent trap cov next old
  exact (row ent trap cov next old.live).tables (occ ent.start.boot cov next.user)

theorem answerOfLive (occ : AtUser Occupied) (schedule : AfterAnswer LiveTables) :
    AfterAnswer Tables := by
  intro w e sig b j i r m x l ent ready cov next lo hi old
  exact (schedule ent ready cov next lo hi old.live).tables (occ ent.start.boot cov next.user)

theorem parkOfLive (occ : AtUser Occupied) (schedule : AfterPark LiveTables) :
    AfterPark Tables := by
  intro w e sig b j i m x l ent parked cov next lo hi old
  exact (schedule ent parked cov next lo hi old.live).tables (occ ent.start.boot cov next.user)

omit [Kernel.Proofs.NetworkConfig] in
theorem LiveTables.release {m n a b : Ram} {i : Fin 16} {stack : Addr} {depth : Nat}
    (old : LiveTables m) (ino : Survive m n) (pre : Frame ReadByte m a)
    (desc : Survivors a b) (room : Room stack depth)
    (fr : Frame (SlotModel.FsRecovery.Close.Fixed i stack depth) a b)
    (post : Frame ReadByte b n) : LiveTables n := by
  apply old.transport ino ((survivorsOfReads pre).trans (desc.trans (survivorsOfReads post)))
  intro k _ _ _ _
  have first : position a k = position m k := rowRead pre k 16 64 (by decide)
  have last : position n k = position b k := rowRead post k 16 64 (by decide)
  exact .inl (last.trans ((fixedPosition room fr k).trans first))

theorem closeLive : AtResult LiveTables CloseAt := by
  intro w e sig boot j i n ip t c _ _ ans old
  have ino := ans.survive
  obtain ⟨_,_,_,src,_,_,x,y,_,_,fresh,hd,_,_,_,_,_,_,_,_,v,ex,_,vm⟩ := ans
  have pre : Frame ReadByte (traceWith e sig boot j).cpu.external x.ram := by
    intro p hp
    rw [hd.mem]
    exact (fresh.afterPush.frame p (onReads i hp).2).trans (src.frame p hp.input)
  have room := SlotModel.FsRecovery.SysClose.room
  exact old.release ino pre (ex.survivors room) room (ex.frame room)
    (vm.mem.mono fun _ hp => ReadByte.input hp)

theorem dupLive : AtResult LiveTables DupAt := by
  intro w e sig boot j i n ip t c _ _ ans old
  have ino := ans.survive
  obtain ⟨_,_,_,src,_,h,x,y,_,_,_,fresh,hd,mt,_,_,_,_,_,_,_,v,_,ex,_,vm⟩ := ans
  have pre : Frame ReadByte (traceWith e sig boot j).cpu.external h.cpu.external := by
    intro p hp
    exact (toDup2Entry fresh hd mt p (onReads i hp)).trans (src.frame p hp.input)
  have desc : Survivors h.cpu.external v.ram := by
    rcases ex.chan with kept | ⟨_,_,kept,_⟩ <;> exact kept.files
  exact old.release ino pre desc room96 ex.frame
    (vm.mem.mono fun _ hp => ReadByte.input hp)

theorem closeHandler (live : AtUser Occupied) (answer : AfterAnswer LiveTables) :
    Handler (fun nr => nr = 5) :=
  handlerOfLive (select := fun nr => nr = 5) live
    (closeRow (P := LiveTables) LiveTables.replyFrame answer closeLive)

theorem dupHandler (live : AtUser Occupied) (answer : AfterAnswer LiveTables) :
    Handler (fun nr => nr = 28) :=
  handlerOfLive (select := fun nr => nr = 28) live
    (dupRow (P := LiveTables) LiveTables.replyFrame answer dupLive)

end Kernel.Proofs.Direct.ProcessFiles.Regular

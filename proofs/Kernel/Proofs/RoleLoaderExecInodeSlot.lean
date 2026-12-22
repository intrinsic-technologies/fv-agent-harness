import Kernel.Proofs.ProcRecoveryLoadMul
import Kernel.Proofs.ProcRecoveryLoadBeginSites
import Kernel.Proofs.ProcRecoveryLoadEndSites
import Kernel.Proofs.ProcRecoveryLoadCaller
import Kernel.Proofs.ProcRecoveryLoadStack
import Kernel.Proofs.ProcRecoveryLoadEnter
import Kernel.Proofs.ProcRecoveryLoadRow
import Kernel.Proofs.ProcRecoveryLoadFields
import Kernel.Proofs.ProcRecoveryLoadSegment
import Kernel.Proofs.ProcRecoveryLoadFrame
import Kernel.Proofs.ProcRecoveryLoadMapCall
import Kernel.Proofs.ProcRecoveryLoadMapFrame
import Kernel.Proofs.ProcRecoveryLoadMapTail
import Kernel.Proofs.ProcRecoveryLoadMapRound
import Kernel.Proofs.ProcRecoveryLoadMapLoop
import Kernel.Proofs.ProcRecoveryLoadLoopSites
import Kernel.Proofs.ProcRecoveryLoadCopyStart
import Kernel.Proofs.ProcRecoveryLoadLookup
import Kernel.Proofs.ProcRecoveryLoadSelect
import Kernel.Proofs.ProcRecoveryLoadDestination
import Kernel.Proofs.ProcRecoveryLoadCopySites
import Kernel.Proofs.ProcRecoveryLoadFile
import Kernel.Proofs.ProcRecoveryLoadRange
import Kernel.Proofs.ProcRecoveryLoadTransfer
import Kernel.Proofs.ProcRecoveryLoadFill
import Kernel.Proofs.RoleLoaderExecInodeRead
import Kernel.Proofs.SlotModelReuse
import Kernel.Proofs.UserMapRunSlotVa

namespace Kernel.Proofs.Direct.SlotModel
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

slot_rule ProcRecovery.Load.imul32Imm8_ok
slot_rule ProcRecovery.Load.rowOffset
slot_rule ProcRecovery.Load.ip2062bd
slot_rule ProcRecovery.Load.ip2062c1
slot_rule ProcRecovery.Load.ip2062c5
slot_rule ProcRecovery.Load.ip2062c9
slot_rule ProcRecovery.Load.ip2062cf
slot_rule ProcRecovery.Load.ip2062d2
slot_rule ProcRecovery.Load.ip2062d4
slot_rule ProcRecovery.Load.ip2062d8
slot_rule ProcRecovery.Load.ip2062e0
slot_rule ProcRecovery.Load.ip2062e3
slot_rule ProcRecovery.Load.ip2062e8
slot_rule ProcRecovery.Load.ip2062ef
slot_rule ProcRecovery.Load.ip2062f5
slot_rule ProcRecovery.Load.ip2062f9
slot_rule ProcRecovery.Load.ip206300
slot_rule ProcRecovery.Load.ip206304
slot_rule ProcRecovery.Load.ip20630b
slot_rule ProcRecovery.Load.ip206312
slot_rule ProcRecovery.Load.ip206316
slot_rule ProcRecovery.Load.ip20631d
slot_rule ProcRecovery.Load.ip206320
slot_rule ProcRecovery.Load.ip206327
slot_rule ProcRecovery.Load.ip20632b
slot_rule ProcRecovery.Load.ip20632f
slot_rule ProcRecovery.Load.ip206333
slot_rule ProcRecovery.Load.ip206336
slot_rule ProcRecovery.Load.ip206338
slot_rule ProcRecovery.Load.ip206340
slot_rule ProcRecovery.Load.ip206343
slot_rule ProcRecovery.Load.ip206346
slot_rule ProcRecovery.Load.ip20634b
slot_rule ProcRecovery.Load.ip20634e
slot_rule ProcRecovery.Load.ip206354
slot_rule ProcRecovery.Load.ip20635b
slot_rule ProcRecovery.Load.ip20635e
slot_rule ProcRecovery.Load.ip2064c3
slot_rule ProcRecovery.Load.ip2064c5
slot_rule ProcRecovery.Load.ip2064c9
slot_rule ProcRecovery.Load.ip2064cb
slot_rule ProcRecovery.Load.ip2064d3
slot_rule ProcRecovery.Load.ip2064d5
slot_rule ProcRecovery.Load.ip2064d9
slot_rule ProcRecovery.Load.ip2064dc
slot_rule ProcRecovery.Load.ip2064df
slot_rule ProcRecovery.Load.ip2064e3
slot_rule ProcRecovery.Load.ip2064e7
slot_rule ProcRecovery.Load.ip2064eb
slot_rule ProcRecovery.Load.ip2064ef
slot_rule ProcRecovery.Load.ip2064f3
slot_rule ProcRecovery.Load.ip2064f5
slot_rule ProcRecovery.Load.ip2064f7
slot_rule ProcRecovery.Load.ip2064fa
slot_rule ProcRecovery.Load.ip2064fd
slot_rule ProcRecovery.Load.ip206500
slot_rule ProcRecovery.Load.ip206506
slot_rule ProcRecovery.Load.ip206508
slot_rule ProcRecovery.Load.ip20650a
slot_rule ProcRecovery.Load.ip20650e
slot_rule ProcRecovery.Load.pushFrame
slot_rule ProcRecovery.Load.fromCall
slot_rule ProcRecovery.Load.sourceAfter
slot_rule ProcRecovery.Load.Caller.count
slot_rule ProcRecovery.Load.pushes
slot_rule ProcRecovery.Load.pops
slot_rule ProcRecovery.Load.Caller.below
end Kernel.Proofs.Direct.SlotModel
namespace Kernel.Proofs.Direct.SlotModel.ProcRecovery.Load
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
set_option autoImplicit false
theorem Caller.stackArea {i : Fin 16} {s src info : Addr} {x : View}
    (h : Direct.ProcRecovery.Load.Caller i s src info x) (k len : Nat)
    (small : k ≤ 256) (fit : len ≤ k+16) : Inside SlotModel.Workspace (s-bump k) len := by
  have := h.below k small
  have := h.low
  have := h.stack
  have := h.dest
  have := h.high
  exact ⟨by omega,by omega,fun _ l u => .inr (.inl ⟨by omega,by omega⟩)⟩
end Kernel.Proofs.Direct.SlotModel.ProcRecovery.Load
namespace Kernel.Proofs.Direct.SlotModel
slot_rule ProcRecovery.Load.Caller.saved
end Kernel.Proofs.Direct.SlotModel
namespace Kernel.Proofs.Direct.SlotModel.ProcRecovery.Load
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
set_option autoImplicit false
theorem Caller.header {i : Fin 16} {s src info : Addr} {x : View}
    (h : Direct.ProcRecovery.Load.Caller i s src info x) : Inside Direct.Inputs info 20 :=
  Direct.ProcRecovery.Load.Caller.header h
end Kernel.Proofs.Direct.SlotModel.ProcRecovery.Load
namespace Kernel.Proofs.Direct.SlotModel
slot_rule ProcRecovery.Load.Caller.words
slot_rule ProcRecovery.Load.save
slot_rule ProcRecovery.Load.release
slot_rule ProcRecovery.Load.leave
slot_rule ProcRecovery.Load.Caller.savedCount
slot_rule ProcRecovery.Load.beginRows
slot_rule ProcRecovery.Load.enter
slot_rule ProcRecovery.Load.started_frame
slot_rule ProcRecovery.Load.started_fields
end Kernel.Proofs.Direct.SlotModel
namespace Kernel.Proofs.Direct.SlotModel.ProcRecovery.Load
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
set_option autoImplicit false
theorem rowArea {j : Nat} (hi : j < 16) : Inside Direct.Inputs (Direct.ProcRecovery.phAt j) 56 :=
  Direct.ProcRecovery.Load.rowArea hi
end Kernel.Proofs.Direct.SlotModel.ProcRecovery.Load
namespace Kernel.Proofs.Direct.SlotModel
slot_rule ProcRecovery.Load.classify
slot_rule ProcRecovery.Load.Selected.skip
slot_rule ProcRecovery.Load.nextFlag
slot_rule ProcRecovery.Load.advance
slot_rule ProcRecovery.Load.Caller.spill
slot_rule ProcRecovery.Load.Fields.frame
slot_rule ProcRecovery.Load.storeSpill
slot_rule ProcRecovery.Load.spillFrames
slot_rule ProcRecovery.Load.segmentFields
slot_rule ProcRecovery.Load.segmentReads
slot_rule ProcRecovery.Load.firstValid
slot_rule ProcRecovery.Load.rowAddress
slot_rule ProcRecovery.Load.fields
slot_rule ProcRecovery.Load.mapStart
slot_rule ProcRecovery.Load.segment
slot_rule ProcRecovery.Load.entries_pages
slot_rule ProcRecovery.Load.pte_window
slot_rule ProcRecovery.Load.page_window
slot_rule ProcRecovery.Load.table_byte
slot_rule ProcRecovery.Load.other_pages
slot_rule ProcRecovery.Load.other_installed
slot_rule ProcRecovery.Load.upper_free
slot_rule ProcRecovery.Load.service_free
slot_rule ProcRecovery.Load.Page.small
slot_rule ProcRecovery.Load.Caller.space
slot_rule ProcRecovery.Load.Caller.pushFrame
slot_rule ProcRecovery.Load.Caller.pushTables
slot_rule ProcRecovery.Load.Caller.pushNested
slot_rule ProcRecovery.Load.Space.pushed
slot_rule ProcRecovery.Load.Base.returnSlot
slot_rule ProcRecovery.Load.mapCall
slot_rule ProcRecovery.Load.Change.trans
slot_rule ProcRecovery.Load.Page.pte_read
slot_rule ProcRecovery.Load.Page.log
slot_rule ProcRecovery.Load.Page.cost
slot_rule ProcRecovery.Load.Page.updated
slot_rule ProcRecovery.Load.MapCall.tables
slot_rule ProcRecovery.Load.MapCall.frame
slot_rule ProcRecovery.Load.MapCall.change
slot_rule ProcRecovery.Load.Page.increment
slot_rule ProcRecovery.Load.Page.next
slot_rule ProcRecovery.Load.Page.covers
slot_rule ProcRecovery.Load.mapTail
slot_rule ProcRecovery.Load.roundCost_bound
slot_rule ProcRecovery.Load.mapRound
slot_rule ProcRecovery.Load.charge_bound
slot_rule ProcRecovery.Load.Page.left
slot_rule ProcRecovery.Load.Round.last
slot_rule ProcRecovery.Load.Round.follow
slot_rule ProcRecovery.Load.mapLoop
slot_rule ProcRecovery.Load.mapSegment
slot_rule ProcRecovery.Load.ip206360
slot_rule ProcRecovery.Load.ip206368
slot_rule ProcRecovery.Load.ip20636b
slot_rule ProcRecovery.Load.ip206370
slot_rule ProcRecovery.Load.ip206373
slot_rule ProcRecovery.Load.ip206377
slot_rule ProcRecovery.Load.ip206381
slot_rule ProcRecovery.Load.ip206385
slot_rule ProcRecovery.Load.ip206388
slot_rule ProcRecovery.Load.ip20638c
slot_rule ProcRecovery.Load.ip20638e
slot_rule ProcRecovery.Load.ip206391
slot_rule ProcRecovery.Load.ip206396
slot_rule ProcRecovery.Load.ip206399
slot_rule ProcRecovery.Load.ip20639c
slot_rule ProcRecovery.Load.ip20639e
slot_rule ProcRecovery.Load.ip2063a0
slot_rule ProcRecovery.Load.ip2063a6
slot_rule ProcRecovery.Load.ip2063aa
slot_rule ProcRecovery.Load.ip2063ad
slot_rule ProcRecovery.Load.ip2063b3
slot_rule ProcRecovery.Load.ip2063b7
slot_rule ProcRecovery.Load.ip2063bb
slot_rule ProcRecovery.Load.ip2063be
slot_rule ProcRecovery.Load.ip2063c1
slot_rule ProcRecovery.Load.ip2063c6
slot_rule ProcRecovery.Load.ip2063c9
slot_rule ProcRecovery.Load.ip2063cf
slot_rule ProcRecovery.Load.ip2063d5
slot_rule ProcRecovery.Load.ip2063db
slot_rule ProcRecovery.Load.ip2063de
slot_rule ProcRecovery.Load.ip2063e1
slot_rule ProcRecovery.Load.ip2063e5
slot_rule ProcRecovery.Load.ip2063e9
slot_rule ProcRecovery.Load.ip2063ec
slot_rule ProcRecovery.Load.ip2063ee
slot_rule ProcRecovery.Load.ip2063f1
slot_rule ProcRecovery.Load.ip2063f5
slot_rule ProcRecovery.Load.ip2063f8
slot_rule ProcRecovery.Load.ip2063fc
slot_rule ProcRecovery.Load.ip206406
slot_rule ProcRecovery.Load.ip206409
slot_rule ProcRecovery.Load.ip20640c
slot_rule ProcRecovery.Load.ip206410
slot_rule ProcRecovery.Load.ip206413
end Kernel.Proofs.Direct.SlotModel
namespace Kernel.Proofs.Direct.SlotModel.ProcRecovery.Load
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
set_option autoImplicit false
theorem Caller.stackInput {i : Fin 16} {s src info : Addr} {x : View}
    (h : Direct.ProcRecovery.Load.Caller i s src info x) (k : Nat) (small : k ≤ 256) :
    Inside Direct.Inputs (s-bump k) 8 :=
  Direct.ProcRecovery.Load.Caller.stackInput h k small
end Kernel.Proofs.Direct.SlotModel.ProcRecovery.Load
namespace Kernel.Proofs.Direct.SlotModel
slot_rule ProcRecovery.Load.copyStart
slot_rule ProcRecovery.Load.errorFrame
slot_rule ProcRecovery.Load.copyTest
slot_rule ProcRecovery.Load.callLookup
slot_rule ProcRecovery.Load.LookupCall.mapped
slot_rule ProcRecovery.Load.LookupCall.frame
slot_rule ProcRecovery.Load.lookup
slot_rule ProcRecovery.Load.MapExit.current
slot_rule ProcRecovery.Load.physical_nat
slot_rule ProcRecovery.Load.physical_high
slot_rule ProcRecovery.Load.physical_nonzero
slot_rule ProcRecovery.Load.Caller.offLookup
slot_rule ProcRecovery.Load.clip
slot_rule ProcRecovery.Load.target
slot_rule ProcRecovery.Load.Destination.bound
slot_rule ProcRecovery.Load.Destination.high
slot_rule ProcRecovery.Load.Destination.shift
slot_rule ProcRecovery.Load.Destination.store
slot_rule ProcRecovery.Load.Destination.offKey
slot_rule ProcRecovery.Load.Destination.log
slot_rule ProcRecovery.Load.ip206415
slot_rule ProcRecovery.Load.ip206419
slot_rule ProcRecovery.Load.ip20641d
slot_rule ProcRecovery.Load.ip206421
slot_rule ProcRecovery.Load.ip206425
slot_rule ProcRecovery.Load.ip206428
slot_rule ProcRecovery.Load.ip20642b
slot_rule ProcRecovery.Load.ip20642e
slot_rule ProcRecovery.Load.ip206431
slot_rule ProcRecovery.Load.ip206433
slot_rule ProcRecovery.Load.ip206436
slot_rule ProcRecovery.Load.ip206438
slot_rule ProcRecovery.Load.ip20643a
slot_rule ProcRecovery.Load.ip20643c
slot_rule ProcRecovery.Load.ip206440
slot_rule ProcRecovery.Load.ip206443
slot_rule ProcRecovery.Load.ip206446
slot_rule ProcRecovery.Load.ip20644b
slot_rule ProcRecovery.Load.ip20644e
slot_rule ProcRecovery.Load.ip206454
slot_rule ProcRecovery.Load.ip206456
slot_rule ProcRecovery.Load.ip20645e
slot_rule ProcRecovery.Load.ip206470
slot_rule ProcRecovery.Load.ip206478
slot_rule ProcRecovery.Load.ip20647a
slot_rule ProcRecovery.Load.ip20647f
slot_rule ProcRecovery.Load.ip206481
slot_rule ProcRecovery.Load.ip206483
slot_rule ProcRecovery.Load.ip20648b
slot_rule ProcRecovery.Load.ip20648d
slot_rule ProcRecovery.Load.ip206491
slot_rule ProcRecovery.Load.ip206495
slot_rule ProcRecovery.Load.ip206498
slot_rule ProcRecovery.Load.ip20649c
slot_rule ProcRecovery.Load.ip2064a6
slot_rule ProcRecovery.Load.ip2064a9
slot_rule ProcRecovery.Load.ip2064ac
slot_rule ProcRecovery.Load.ip2064b0
slot_rule ProcRecovery.Load.ip2064b3
slot_rule ProcRecovery.Load.ip2064b6
slot_rule ProcRecovery.Load.ip2064b9
slot_rule ProcRecovery.Load.ip2064be
slot_rule ProcRecovery.Load.fileSize
slot_rule ProcRecovery.Load.fileCount
slot_rule ProcRecovery.Load.selectFile
end Kernel.Proofs.Direct.SlotModel
namespace Kernel.Proofs.Direct.SlotModel.ProcRecovery.Load
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
set_option autoImplicit false
theorem Caller.srcRange {i : Fin 16} {s src info : Addr} {x : View}
    (h : Direct.ProcRecovery.Load.Caller i s src info x) : Inside Direct.Inputs src 24 :=
  Direct.ProcRecovery.Load.Caller.srcRange h
end Kernel.Proofs.Direct.SlotModel.ProcRecovery.Load
namespace Kernel.Proofs.Direct.SlotModel
slot_rule ProcRecovery.Load.Caller.srcFrame
slot_rule ProcRecovery.Load.rangeCheck
slot_rule ProcRecovery.Load.moduleBranch
slot_rule ProcRecovery.Load.inodeBranch
slot_rule ProcRecovery.Load.Caller.scratchFrame
slot_rule ProcRecovery.Load.Caller.scratchBack
slot_rule ProcRecovery.Load.transfer
slot_rule ProcRecovery.Load.Transfer.trans
slot_rule ProcRecovery.Load.Transfer.nested
slot_rule ProcRecovery.Load.Transfer.tables
slot_rule ProcRecovery.Load.Transfer.space
slot_rule ProcRecovery.Load.stepBack
slot_rule ProcRecovery.Load.Clipped.fillBytes
end Kernel.Proofs.Direct.SlotModel
namespace Kernel.Proofs.Direct.SlotModel.ProcRecovery.Load
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
set_option autoImplicit false
structure FillCall (i : Fin 16) (s done d count : Addr) (z t : View) : Prop where
  call : SlotModel.HighCopy.FillCaller (s-128) 0x206396 (HighCopy.kva d) d count.toNat t
  zero : t.regs[6] = 0
  bp : t.regs[5] = s
  proc : t.regs[12] = Kernel.Spec.Guarantees.Transport.proc .pinned i
  progress : t.regs[15] = done
  bytes : t.regs[13] = count
  mem : t.ram = Direct.ProcRecovery.Load.pushed s 0x206396 z.ram
end Kernel.Proofs.Direct.SlotModel.ProcRecovery.Load
namespace Kernel.Proofs.Direct.SlotModel
slot_rule ProcRecovery.Load.fillCall
slot_rule ProcRecovery.Load.fillReturn
slot_rule ProcRecovery.Load.fill
slot_rule ProcRecovery.Load.inodeCall
slot_rule ProcRecovery.Load.inodeReturn

end Kernel.Proofs.Direct.SlotModel

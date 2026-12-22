import Kernel.Proofs.NicBarRead
import Kernel.Proofs.RxPostSelect
import Kernel.Proofs.NetRunRxStores
import Kernel.Proofs.World

namespace Kernel.Proofs.Direct.NicBar
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena
open scoped Kernel.Proofs.Direct.Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def firstRx : IoQueue :=
  { cqBase := enaRxCqBase, depth := 256, cqId := 1, cqLive := true, sqBase := some enaRxSqBase }

structure RxEmpty (d : Ena.Device) : Prop where
  queue : d.rx = some firstRx
  pool : d.ctrl.rxPool = []
  pending : d.ctrl.pendingRx = none
  backlog : d.ctrl.rxBacklog = []

def RxDescriptor (pos : Nat) (d : ByteArray) : Prop :=
  d.size = 16 ∧ field d 3 1 = 0x3c + phase pos 256 ∧ field d 0 2 = 2048 ∧
    field d 4 2 = pos ∧ field d 8 6 = enaRxBufBase + pos * 2048

def RxEntries (m : Ram) (n : Nat) : Prop :=
  ∀ pos < n, ∃ d : ByteArray, readBytes m (NetRun.rxEntry pos) 16 = some d ∧ RxDescriptor pos d

def rxImage (m : Ram) (pos : Nat) : ByteArray :=
  (readBytes m (NetRun.rxEntry pos) 16).getD ByteArray.empty

def firstPool (m : Ram) : List (Nat × Array UInt8) :=
  (List.range 32).map fun pos => (pos,(rxImage m pos).data)

variable {cfg : Ena.Config} {m n : Ram} {k pos : Nat}

theorem RxEntries.image (h : RxEntries m k) (hp : pos < k) :
    readBytes m (NetRun.rxEntry pos) 16 = some (rxImage m pos) ∧ RxDescriptor pos (rxImage m pos) := by
  obtain ⟨d,rd,desc⟩ := h pos hp
  unfold rxImage
  rw [rd]
  exact ⟨rfl,desc⟩

theorem RxEntries.posted (h : RxEntries m 32) :
    (List.range' 0 32).mapM (fun pos =>
      (readBytes m (ringEntry enaRxSqBase 256 16 pos) 16).map (fun desc => (pos,desc.data))) =
      some (firstPool m) := by
  have aux (xs : List Nat) (sub : ∀ x ∈ xs, x < 32) :
      xs.mapM (fun pos => (readBytes m (NetRun.rxEntry pos) 16).map (fun desc => (pos,desc.data))) =
        some (xs.map fun pos => (pos,(rxImage m pos).data)) := by
    induction xs with
    | nil => rfl
    | cons p xs ih =>
      rw [List.mapM_cons,(h.image (sub p (.head _))).1]
      simp only [Option.map_some,List.map_cons]
      rw [ih (fun x hx => sub _ (.tail _ hx))]
      rfl
  rw [← List.range_eq_range']
  exact aux _ (fun _ hp => List.mem_range.mp hp)

theorem RxEntries.ids (h : RxEntries m 32) :
    (firstPool m).map (fun p => field ⟨p.2⟩ 4 2) = List.range 32 := by
  unfold firstPool
  rw [List.map_map]
  have eq : (List.range 32).map (fun pos => field (rxImage m pos) 4 2) =
      (List.range 32).map id := by
    apply List.map_congr_left
    intro pos hp
    exact (h.image (List.mem_range.mp hp)).2.2.2.2.1
  exact eq.trans (List.map_id _)

theorem RxEntries.atPosition (h : RxEntries m 32) {bytes : Array UInt8}
    (hp : (pos,bytes) ∈ firstPool m) : pos < 32 ∧ RxDescriptor pos ⟨bytes⟩ := by
  obtain ⟨j,hj,eq⟩ := List.mem_map.mp hp
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  exact ⟨List.mem_range.mp hj,(h.image (List.mem_range.mp hj)).2⟩

theorem RxEntries.wires (h : RxEntries m 32) : RxPost.Wires (firstPool m) := by
  intro pos data mem
  obtain ⟨lt,desc⟩ := h.atPosition mem
  rw [desc.2.2.2.1]
  exact ⟨lt,desc⟩

theorem rx_post (s : Kernel.Proofs.Checked.Ena.Step cfg n) (dma : cfg.dma = c6iMetalLayout.nicDma)
    (empty : RxEmpty s.nic) (entries : RxEntries s.ram 32) :
    ioNotify s false 32 = withCtrl (withQueue s false {firstRx with posted := 32})
      {s.nic.ctrl with rxPool := firstPool s.ram} := by
  have adv : advance 0 32 256 = some 32 := by decide
  have valid : (!ringValid cfg enaRxSqBase 256 16 || !ringShape cfg enaRxCqBase 256 16) = false := by
    unfold ringValid ringShape Ena.Config.inDma Ena.Config.dmaEnd Ena.Config.dmaBase
    rw [dma]
    decide
  have distinct : ((firstPool s.ram).map (fun p => field ⟨p.2⟩ 4 2)).Nodup := by
    rw [entries.ids]
    decide
  simp only [ioNotify,Id.run,pure,queue,Bool.false_eq_true,ite_false,empty.queue,firstRx,
    Option.isNone_some,adv,show ¬ (0 + 32 > 0 + 256) by decide,valid,entries.posted,
    empty.pool,empty.pending,empty.backlog,Option.toList_none,List.nil_append,List.map_nil,
    List.append_nil,distinct,not_true_eq_false]

end Kernel.Proofs.Direct.NicBar

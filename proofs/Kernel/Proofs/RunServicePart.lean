import Kernel.Proofs.RunServiceOwners
import Kernel.Proofs.RunServiceAsync

namespace Kernel.Proofs.Direct.RunService
open X86.Machine Kernel.Spec Kernel.Proofs.Checked.Ena
open scoped Service
open Service.Shadow (Upon)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

openEnaInternals

variable {h lo i : Nat} {live : List RxCompletion} {m n : Ram}
  {d x : Ena.Device} {c : RxCompletion} {P : History}
  {cfg : Ena.Config} {s : Kernel.Proofs.Checked.Ena.Step cfg m} {q : IoQueue}

def Extended (P : History) (h : Nat) (live : List RxCompletion) (lo : Nat)
    (x : Ena.Device) (n : Ram) :=
  lo ≤ frontier x ∧ ∃ tail, Ring P h (live ++ tail) x n

theorem Ring.extended (inv : Ring P h live d m) (low : lo ≤ frontier d) :
    Extended P h live lo d m := ⟨low,[],by simpa using inv⟩

theorem selected_post (wires : RxPost.Wires d.ctrl.rxPool) {rank : Nat} {p : RxPost}
    (hp : selectPost cfg d q rank = some p) :
    RxPost.id p < 32 ∧ RxPost.addr p = bufBase (RxPost.id p) ∧ RxPost.bufLen p = 2048 ∧
    ∃ post, d.ctrl.rxPool[RxPost.index p]? = some post ∧ poolId post = RxPost.id p := by
  dsimp only [selectPost] at hp
  obtain ⟨_,next⟩ := RxPost.passed hp
  obtain ⟨⟨pos,data⟩,hit,rest⟩ := RxPost.selected next
  obtain ⟨_,check⟩ := RxPost.passed rest
  obtain ⟨_,guarded⟩ := RxPost.passed check
  obtain ⟨_,result⟩ := RxPost.passed guarded
  obtain rfl := Option.some.inj result
  obtain ⟨small,_,_,len,_,addr⟩ := wires (List.mem_of_getElem? hit)
  refine ⟨small,?_,len,_,hit,rfl⟩
  rw [bufBase,Nat.mul_comm 2048]
  exact addr

theorem Ring.write (inv : Ring P h live s.nic s.ram) (dma : cfg.dma = Kernel.Spec.Layout.c6iMetalLayout.nicDma)
    (w : RxWrite) : Ring P h live (writeRxBuffer s w).nic (writeRxBuffer s w).ram := by
  rw [scratch_nic]
  simp only [writeRxBuffer,Id.run,pure]
  split
  · exact inv
  split
  · split
    · rename_i p hp
      split
      · exact inv
      · rename_i bound
        obtain ⟨small,addr,len,post,hit,name⟩ := selected_post inv.wires hp
        have free : RxPost.id p ∈ poolIds s.nic :=
          List.mem_map.mpr ⟨_,List.mem_of_getElem? hit,name⟩
        rw [len] at bound
        rw [addr]
        exact inv.scratch free (payload_ram dma s w.bytes _ small (by omega)).2
    · exact inv
  · exact inv

theorem Ring.writes (inv : Ring P h live s.nic s.ram) (dma : cfg.dma = Kernel.Spec.Layout.c6iMetalLayout.nicDma)
    (ws : List RxWrite) :
    Ring P h live (ws.foldl writeRxBuffer s).nic (ws.foldl writeRxBuffer s).ram := by
  apply List.foldlRecOn (motive := fun u : Kernel.Proofs.Checked.Ena.Step cfg m => Ring P h live u.nic u.ram) _ _ inv
  intro u prev w _
  exact Ring.write (s := u) prev dma w

theorem frontier_reserve (inv : Ring P h live d m) (i : Nat) (c : RxCompletion) :
    frontier (reserve d i c) = frontier d + 1 := by
  have count (x : Ena.Device) :
      frontier x = (x.rx.map IoQueue.head).getD 0 + (waiting x).length := by
    simp only [frontier,waiting,List.length_append,Nat.add_assoc]
  rw [count,count,reserve_rx,reserve_waiting inv.canonical,List.length_append]
  simp [Nat.add_assoc]

theorem Ring.immediate (inv : Ring P h live d m) (idle : d.ctrl.pendingRx = none)
    (acq : Ring P h live (reserve d i c) n) (prod : c.producer = frontier d) :
    Extended P h live (frontier d + 1)
      { d with
        ctrl := {d.ctrl with rxPool := d.ctrl.rxPool.eraseIdx i}
        rx := some {(queueState h live.length) with head := h + live.length + 1} }
      (cqRam n (h + live.length) c) := by
  have empty := inv.canonical idle
  have bound : frontier d = h + live.length := by
    rw [inv.count]
    simp [waiting,idle,empty]
  have pending : (reserve d i c).ctrl.pendingRx = some c := by simp [reserve,idle]
  have pub := acq.publish pending (prod.trans bound)
  have eq : RunService.publish (reserve d i c) (queueState h live.length) =
      { d with
        ctrl := {d.ctrl with rxPool := d.ctrl.rxPool.eraseIdx i}
        rx := some {(queueState h live.length) with head := h + live.length + 1} } := by
    simp [RunService.publish,reserve,idle,popped,empty,queueState]
  rw [← eq]
  refine ⟨?_,[c],pub⟩
  rw [pub.count,bound,List.length_append,List.length_append,List.length_singleton]
  omega

theorem Ring.part (inv : Ring P h live s.nic s.ram) (dma : cfg.dma = Kernel.Spec.Layout.c6iMetalLayout.nicDma)
    (f : ByteArray) (first : Nat) (part : RxPart) (delay : Bool)
    (source : part.metadata.status.toNat &&& 0x0c000000 = 0x0c000000 →
      P (frontier s.nic) (f.extract first (first + part.len))) :
    Upon (fun u => Extended P h live (frontier s.nic + 1) u.nic u.ram)
      (receivePart s f first part delay) := by
  simp only [receivePart]
  apply Upon.input
  intro q hq
  obtain rfl := Option.some.inj (hq.symm.trans inv.queue)
  apply Upon.input
  intro p hp
  apply Upon.checked
  intro bounds
  apply Upon.checked
  intro room
  simp only [Bool.and_eq_true,decide_eq_true_eq] at bounds
  obtain ⟨small,addr,cap,post,hit,name⟩ := selected_post inv.wires hp
  rw [cap] at bounds
  let c : RxCompletion := ⟨RxPost.id p,part.len,part.metadata,RxPost.position p,first,
    h + live.length + s.nic.ctrl.pendingRx.toList.length + s.nic.ctrl.rxBacklog.length⟩
  have prod : c.producer = frontier s.nic := by rw [frontier,inv.queue]; rfl
  let data := f.extract first (first + part.len)
  let cause := DmaCause.payload (RxPost.position p) (RxPost.id p)
  let out := putBytes s (RxPost.addr p + part.metadata.offset.toNat) data cause
  have len : data.size = part.len := by simp only [data,ByteArray.size_extract]; omega
  have written : Payload out.ram c.id c.metadata.offset.toNat data ∧
      Frame (fun a => ¬ RxPost.Buffer c.id a) s.ram out.ram := by
    unfold out
    rw [addr]
    exact payload_ram dma s data cause small (by rw [len]; exact bounds.2)
  have packet : Packet P out.ram c := by
    refine ⟨small,bounds.1.1,bounds.2,data,len,written.1,?_⟩
    rw [prod]
    exact source
  have free : c.id ∈ poolIds s.nic :=
    List.mem_map.mpr ⟨_,List.mem_of_getElem? hit,name⟩
  have acq := (inv.scratch free written.2).acquire hit prod name room packet
  have later := acq.extended (Nat.le_of_eq (frontier_reserve inv (RxPost.index p) c).symm)
  rw [ite_eq_right (show ¬ (!(queueState h live.length).cqLive) = true from Bool.false_ne_true)]
  split
  · rename_i yes
    apply Upon.some
    simp only [withCtrl,bytes_nic]
    simp only [reserve,yes,↓reduceIte] at later
    exact later
  · rename_i no
    have idle : s.nic.ctrl.pendingRx = none := by simpa using no
    split
    · apply Upon.some
      simp only [withCtrl,bytes_nic]
      simp only [reserve,no] at later
      exact later
    · apply Upon.some
      rw [cq_nic,cq_ram dma _ _ rfl rfl]
      simp only [withCtrl,bytes_nic]
      exact inv.immediate idle acq prod

end Kernel.Proofs.Direct.RunService

import Kernel.Proofs.FamilyVmRxCopyPool

namespace Kernel.Proofs.Direct.RunService
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena
open Kernel.Spec.Platform Kernel.Spec.Execution Kernel.Spec.Guarantees
open scoped Service
open Service.Shadow (Upon)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

openEnaInternals

def Written (log : List DmaWrite) (c : RxCompletion) : Prop :=
  ∀ i, i < c.len → ∃ pos b,
    (⟨.payload pos c.id, BitVec.ofNat 64 (bufBase c.id + c.metadata.offset.toNat + i), b⟩ :
      DmaWrite) ∈ log

section growth
variable {cfg : Ena.Config} {m : Ram}

theorem Written.mono {log log' : List DmaWrite} {c : RxCompletion} (h : Written log c)
    (sub : ∀ w ∈ log, w ∈ log') : Written log' c := by
  intro i hi
  obtain ⟨pos,b,mem⟩ := h i hi
  exact ⟨pos,b,sub _ mem⟩

theorem putByte_keep (s : Kernel.Proofs.Checked.Ena.Step cfg m) (pa : Nat) (b : UInt8) (c : DmaCause) {w : DmaWrite}
    (h : w ∈ s.journalRev) : w ∈ (putByte s pa b c).journalRev := by
  dsimp only [putByte]
  split
  · exact List.mem_cons_of_mem _ h
  · exact h

theorem putByte_hit (s : Kernel.Proofs.Checked.Ena.Step cfg m) (pa : Nat) (b : UInt8) (c : DmaCause)
    (ok : cfg.deviceWritable (BitVec.ofNat 64 pa)) :
    (⟨c,BitVec.ofNat 64 pa,b⟩ : DmaWrite) ∈ (putByte s pa b c).journalRev := by
  dsimp only [putByte]
  split
  · exact List.mem_cons_self
  · contradiction

theorem fold_keep {f : Kernel.Proofs.Checked.Ena.Step cfg m → Nat → Kernel.Proofs.Checked.Ena.Step cfg m}
    (keep : ∀ t j {w : DmaWrite}, w ∈ t.journalRev → w ∈ (f t j).journalRev) {w : DmaWrite} :
    ∀ (l : List Nat) (t : Kernel.Proofs.Checked.Ena.Step cfg m), w ∈ t.journalRev → w ∈ (l.foldl f t).journalRev := by
  intro l
  induction l with
  | nil => intro t h; exact h
  | cons a as ih => intro t h; exact ih _ (keep t a h)

theorem fold_hit {f : Kernel.Proofs.Checked.Ena.Step cfg m → Nat → Kernel.Proofs.Checked.Ena.Step cfg m} {i : Nat} {w : DmaWrite}
    (keep : ∀ t j {w : DmaWrite}, w ∈ t.journalRev → w ∈ (f t j).journalRev)
    (hit : ∀ t, w ∈ (f t i).journalRev) :
    ∀ (l : List Nat) (t : Kernel.Proofs.Checked.Ena.Step cfg m), i ∈ l → w ∈ (l.foldl f t).journalRev := by
  intro l
  induction l with
  | nil => intro t h; simp at h
  | cons a as ih =>
    intro t h
    rcases List.mem_cons.mp h with rfl | h'
    · exact fold_keep keep as _ (hit t)
    · exact ih _ h'

theorem putBytes_keep (s : Kernel.Proofs.Checked.Ena.Step cfg m) (addr : Nat) (data : ByteArray) (c : DmaCause)
    {w : DmaWrite} (h : w ∈ s.journalRev) : w ∈ (putBytes s addr data c).journalRev := by
  unfold putBytes
  exact fold_keep (fun t j {_} hw => putByte_keep t _ _ _ hw) _ _ h

theorem putBytes_hit (s : Kernel.Proofs.Checked.Ena.Step cfg m) (addr : Nat) (data : ByteArray) (c : DmaCause)
    (ok : ∀ i, i < data.size → cfg.deviceWritable (BitVec.ofNat 64 (addr+i))) {i : Nat}
    (hi : i < data.size) :
    (⟨c,BitVec.ofNat 64 (addr+i),data[i]!⟩ : DmaWrite) ∈ (putBytes s addr data c).journalRev := by
  unfold putBytes
  exact fold_hit (f := fun t j => putByte t (addr + j) data[j]! c)
    (fun t j {_} hw => putByte_keep t (addr + j) data[j]! c hw)
    (fun t => putByte_hit t (addr + i) data[i]! c (ok i hi)) _ _ (List.mem_range.mpr hi)

theorem putField_keep (s : Kernel.Proofs.Checked.Ena.Step cfg m) (addr len val : Nat) (c : DmaCause)
    {w : DmaWrite} (h : w ∈ s.journalRev) : w ∈ (putField s addr len val c).journalRev := by
  unfold putField
  exact fold_keep (fun t j {_} hw => putByte_keep t _ _ _ hw) _ _ h

theorem writeRxCq_keep (s : Kernel.Proofs.Checked.Ena.Step cfg m) (q : IoQueue) (c : RxCompletion)
    {w : DmaWrite} (h : w ∈ s.journalRev) : w ∈ (writeRxCq s q c).journalRev := by
  dsimp only [writeRxCq]
  change w ∈ (putField _ _ _ _ _).journalRev
  repeat' first
    | exact h
    | apply putField_keep

theorem writeRxBuffer_keep (s : Kernel.Proofs.Checked.Ena.Step cfg m) (wr : RxWrite) {w : DmaWrite}
    (h : w ∈ s.journalRev) : w ∈ (writeRxBuffer s wr).journalRev := by
  simp only [writeRxBuffer,Id.run,pure]
  repeat' first
    | exact h
    | exact putBytes_keep _ _ _ _ h
    | split

end growth

section part
variable {cfg : Ena.Config} {m n : Ram} {s : Kernel.Proofs.Checked.Ena.Step cfg m} {d : Ena.Device}
  {h lo i : Nat} {live S : List RxCompletion} {c : RxCompletion} {P : History}

def ExtJ (P : History) (h : Nat) (live : List RxCompletion) (lo : Nat) (S : List RxCompletion)
    (x : Ena.Device) (n : Ram) (log : List DmaWrite) : Prop :=
  lo ≤ frontier x ∧ ∃ tail, Ring P h (live ++ tail) x n ∧ Keeps S (live ++ tail) x ∧
    ∀ c ∈ live ++ tail ++ waiting x, lo ≤ c.producer → Written log c

theorem Ring.immediateJ (inv : Ring P h live d m) (idle : d.ctrl.pendingRx = none)
    (acq : Ring P h live (reserve d i c) n) (prod : c.producer = frontier d)
    (keep : Keeps S live d) {log : List DmaWrite} (low : lo ≤ frontier d + 1)
    (old : ∀ e ∈ live ++ waiting d, lo ≤ e.producer → Written log e) (fresh : Written log c) :
    ExtJ P h live lo S
      { d with
        ctrl := {d.ctrl with rxPool := d.ctrl.rxPool.eraseIdx i}
        rx := some {(queueState h live.length) with head := h + live.length + 1} }
      (cqRam n (h + live.length) c) log := by
  have empty := inv.canonical idle
  have none : waiting d = [] := by simp [waiting,idle,empty]
  have bound : frontier d = h + live.length := by
    rw [inv.count]
    simp [waiting,idle,empty]
  have pending : (reserve d i c).ctrl.pendingRx = some c := by simp [reserve,idle]
  have nb : (reserve d i c).ctrl.rxBacklog = [] := by simp [reserve,idle,empty]
  have pub := acq.publish pending (prod.trans bound)
  have eq : RunService.publish (reserve d i c) (queueState h live.length) =
      { d with
        ctrl := {d.ctrl with rxPool := d.ctrl.rxPool.eraseIdx i}
        rx := some {(queueState h live.length) with head := h + live.length + 1} } := by
    simp [RunService.publish,reserve,idle,popped,empty,queueState]
  rw [← eq]
  refine ⟨?_,[c],pub,?_,?_⟩
  · rw [pub.count,List.length_append,List.length_append,List.length_singleton]
    omega
  · obtain ⟨more,heq⟩ := keep
    rw [none,List.append_nil] at heq
    refine ⟨more ++ [c],?_⟩
    rw [waiting_publish,heq]
    simp [reserve,idle,empty]
  · intro e he hl
    rw [waiting_publish,nb,List.append_nil] at he
    rcases List.mem_append.mp he with o | nw
    · exact old e (List.mem_append_left _ o) hl
    · rw [List.mem_singleton.mp nw]
      exact fresh

theorem Ring.partJ (inv : Ring P h live s.nic s.ram) (keep : Keeps S live s.nic)
    (dma : cfg.dma = Kernel.Spec.Layout.c6iMetalLayout.nicDma) (low : lo ≤ frontier s.nic)
    (wr : ∀ e ∈ live ++ waiting s.nic, lo ≤ e.producer → Written s.journalRev e)
    (f : ByteArray) (first : Nat) (part : RxPart) (delay : Bool)
    (source : part.metadata.status.toNat &&& 0x0c000000 = 0x0c000000 →
      P (frontier s.nic) (f.extract first (first + part.len))) :
    Upon (fun u => ExtJ P h live lo S u.nic u.ram u.journalRev)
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
  have ok : ∀ j, j < data.size →
      cfg.deviceWritable (BitVec.ofNat 64 (RxPost.addr p + part.metadata.offset.toNat + j)) := by
    intro j hj
    rw [addr]
    apply writable dma
    right
    have hi : bufBase (RxPost.id p) + 2048 ≤ 0x1620000 := by unfold bufBase; omega
    have lo' : 0x1610000 ≤ bufBase (RxPost.id p) := by unfold bufBase; omega
    rw [len] at hj
    rw [addr_nat (by omega)]
    omega
  have keepW : ∀ e ∈ live ++ waiting s.nic, lo ≤ e.producer → Written out.journalRev e :=
    fun e he hl => (wr e he hl).mono fun _ m' => putBytes_keep _ _ _ _ m'
  have newW : Written out.journalRev c := by
    intro j hj
    refine ⟨RxPost.position p,data[j]!,?_⟩
    have mem := putBytes_hit s (RxPost.addr p + part.metadata.offset.toNat) data cause ok
      (i := j) (by rw [len]; exact hj)
    show (⟨.payload (RxPost.position p) (RxPost.id p),
      BitVec.ofNat 64 (bufBase (RxPost.id p) + part.metadata.offset.toNat + j),data[j]!⟩ :
        DmaWrite) ∈ out.journalRev
    rw [← addr]
    exact mem
  have keepR : Keeps S live (reserve s.nic (RxPost.index p) c) := by
    obtain ⟨more,heq⟩ := keep
    refine ⟨more ++ [c],?_⟩
    rw [reserve_waiting inv.canonical]
    simp only [← List.append_assoc,heq]
  have later : ExtJ P h live lo S (reserve s.nic (RxPost.index p) c) out.ram out.journalRev := by
    refine ⟨?_,[],by simpa using acq,by simpa using keepR,?_⟩
    · rw [frontier_reserve inv (RxPost.index p) c]
      omega
    · intro e he hl
      rw [List.append_nil,reserve_waiting inv.canonical,← List.append_assoc] at he
      rcases List.mem_append.mp he with o | nw
      · exact keepW e o hl
      · rw [List.mem_singleton.mp nw]
        exact newW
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
      exact inv.immediateJ idle acq prod keep (by omega)
        (fun e he hl => (keepW e he hl).mono fun _ m' => writeRxCq_keep _ _ _ m')
        (newW.mono fun _ m' => writeRxCq_keep _ _ _ m')

theorem ExtJ.part (ext : ExtJ P h live lo S s.nic s.ram s.journalRev)
    (dma : cfg.dma = Kernel.Spec.Layout.c6iMetalLayout.nicDma)
    (f : ByteArray) (first : Nat) (part : RxPart) (delay : Bool)
    (source : part.metadata.status.toNat &&& 0x0c000000 = 0x0c000000 →
      P (frontier s.nic) (f.extract first (first + part.len))) :
    Upon (fun u => ExtJ P h live lo S u.nic u.ram u.journalRev)
      (receivePart s f first part delay) := by
  obtain ⟨le,tail,ring,keep,wr⟩ := ext
  apply (ring.partJ keep dma le wr f first part delay source).mono
  rintro u ⟨advance,more,next,kept,wu⟩
  refine ⟨advance,tail ++ more,by rw [← List.append_assoc]; exact next,
    by rw [← List.append_assoc]; exact kept,fun e he hl => wu e ?_ hl⟩
  simpa [List.append_assoc] using he

theorem ExtJ.fragments (ext : ExtJ P h live lo S s.nic s.ram s.journalRev)
    (dma : cfg.dma = Kernel.Spec.Layout.c6iMetalLayout.nicDma) (f : ByteArray) (parts : List RxPart) (delay : Bool)
    (source : ∀ p, lo ≤ p → P p f) :
    Upon (fun u => ExtJ P h live lo S u.nic u.ram u.journalRev)
      (receiveParts s f parts delay) := by
  let State := fun y : Kernel.Proofs.Checked.Ena.Step cfg m × Nat => ExtJ P h live lo S y.1.nic y.1.ram y.1.journalRev
  simp only [receiveParts]
  apply Upon.checked
  intro _
  apply Upon.bind (P := State)
  · apply Upon.each (P := State) (a := (s,0)) ext
    rintro part ⟨u,first⟩ before
    apply Upon.checked
    intro guard
    have onEnds : part.metadata.status.toNat &&& 0x0c000000 = 0x0c000000 →
        P (frontier u.nic) (f.extract first (first + part.len)) := by
      intro ends
      rw [RunService.whole_slice _ _ _ ((beq_iff_eq.mp guard).symm.trans ends)]
      exact source _ before.1
    apply (ExtJ.part (s := u) before dma f first part delay onEnds).bind
    intro y hy
    exact .some (.yield hy)
  · rintro ⟨u,j⟩ out
    apply Upon.checked
    intro _
    exact .some out

end part
end Kernel.Proofs.Direct.RunService

namespace Kernel.Proofs.Direct
open X86.Machine Kernel.Spec Kernel.Proofs.Checked.Ena
open scoped Service
open Service.Shadow (Upon)
open RunService (ExtJ Keeps Ring History frontier Written writeRxBuffer_keep)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

openEnaInternals

variable {cfg : Ena.Config} {m : Ram} {s : Kernel.Proofs.Checked.Ena.Step cfg m}
  {h lo : Nat} {live S : List RxCompletion} {P : History}

theorem rxRingArrivalJ (inv : Ring P h live s.nic s.ram) (keep : Keeps S live s.nic)
    (wr : ∀ e ∈ live ++ RunService.waiting s.nic, lo ≤ e.producer → Written s.journalRev e)
    (dma : cfg.dma = Kernel.Spec.Layout.c6iMetalLayout.nicDma) (f : ByteArray) (i : Ena.Input)
    (source : ∀ p, lo ≤ p → P p f) (bound : lo ≤ frontier s.nic) :
    Upon (fun u => ExtJ P h live lo S u.nic u.ram u.journalRev) (receive i s f) := by
  have ext : ExtJ P h live lo S s.nic s.ram s.journalRev :=
    ⟨bound,[],by simpa using inv,by simpa using keep,by simpa using wr⟩
  simp only [receive]
  apply Upon.checked
  intro _
  cases i.rxAction f with
  | ignore => exact .some ext
  | bufferOnly first count =>
    apply Upon.checked
    intro _
    apply Upon.some
    refine ⟨?_,[],?_,?_,?_⟩
    · rw [RunService.scratch_nic]
      exact bound
    · simpa using inv.write dma _
    · rw [RunService.scratch_nic]
      simpa using keep
    · intro e he hl
      rw [List.append_nil,RunService.scratch_nic] at he
      exact (wr e he hl).mono fun _ m' => writeRxBuffer_keep _ _ m'
  | deliver =>
    apply (ext.part dma f 0 _ _ (fun _ => by simpa using source _ bound)).bind
    exact fun _ hu => .some hu
  | fragments parts =>
    apply (ext.fragments dma f parts _ source).bind
    exact fun _ hu => .some hu

end Kernel.Proofs.Direct

namespace Kernel.Proofs.Direct.RunService
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena
open Kernel.Spec.Platform Kernel.Spec.Execution Kernel.Spec.Guarantees
open scoped Service
open Service.Shadow (Upon)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

openEnaInternals

section async
variable {cfg : Ena.Config} {m : Ram} {d : Ena.Device}
  {h : Nat} {live S : List RxCompletion} {P : History}

theorem Ring.old_low (inv : Ring P h live d m) {e : RxCompletion}
    (he : e ∈ live ++ waiting d) : e.producer < frontier d := by
  have o : Ordered h ((live ++ waiting d) ++ []) := by simpa using inv.ranks
  have b := (o.bounds he).2
  rw [inv.count]
  exact b

theorem Ring.asynchronousJ (inv : Ring P h live d m) (keep : Keeps S live d)
    (dma : cfg.dma = Kernel.Spec.Layout.c6iMetalLayout.nicDma) (frame : Option ByteArray) (i : Ena.Input)
    (source : ∀ f, frame = some f → ∀ p, frontier d ≤ p → P p f) :
    let u := Kernel.Proofs.Checked.Ena.deliverAsyncRx cfg d m frame i
    ExtJ P h live (frontier d) S u.nic u.ram u.journalRev := by
  let t := i.rxWrites.foldl writeRxBuffer (start cfg d m)
  have scratch : Ring P h live t.nic t.ram :=
    RunService.Ring.writes (s := start cfg d m) inv dma i.rxWrites
  have same : t.nic = d := RunService.scratches_nic _ _
  have bound : frontier d ≤ frontier t.nic := by rw [same]; exact Nat.le_refl _
  have keepT : Keeps S live t.nic := by rw [same]; exact keep
  have wrT : ∀ e ∈ live ++ waiting t.nic, frontier d ≤ e.producer → Written t.journalRev e := by
    intro e he hl
    rw [same] at he
    have := inv.old_low he
    omega
  have init : ExtJ P h live (frontier d) S t.nic t.ram t.journalRev :=
    ⟨bound,[],by simpa using scratch,by simpa using keepT,by simpa using wrT⟩
  unfold Kernel.Proofs.Checked.Ena.deliverAsyncRx
  cases frame with
  | none => exact init
  | some f => exact (rxRingArrivalJ scratch keepT wrT dma f i (source f rfl) bound).getD init

theorem Ring.arrivalJ {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState} {k : Nat}
    (inv : Ring (Origin e sig b k) h live d m) (keep : Keeps S live d)
    (dma : cfg.dma = Kernel.Spec.Layout.c6iMetalLayout.nicDma) (base : frontier d = produced e sig b k)
    (i : Ena.Input)
    (post : frontier (Kernel.Proofs.Checked.Ena.deliverAsyncRx cfg d m (e.rxFrames k) i).nic =
      produced e sig b (k+1)) :
    let u := Kernel.Proofs.Checked.Ena.deliverAsyncRx cfg d m (e.rxFrames k) i
    ExtJ (Origin e sig b (k+1)) h live (produced e sig b k) S u.nic u.ram u.journalRev := by
  let Q : History := fun r f =>
    Origin e sig b k r f ∨ (produced e sig b k ≤ r ∧ e.rxFrames k = some f)
  have before : Ring Q h live d m := inv.map (fun _ _ _ src => .inl src)
  obtain ⟨low,tail,nxt,kept,wu⟩ := before.asynchronousJ keep dma (e.rxFrames k) i
    (fun _ eq _ le => .inr ⟨base ▸ le,eq⟩)
  refine ⟨base ▸ low,tail,nxt.map ?_,kept,fun c hc hl => wu c hc (base ▸ hl)⟩
  intro r lt f src
  exact Origin.next src (post ▸ lt)

end async

end Kernel.Proofs.Direct.RunService

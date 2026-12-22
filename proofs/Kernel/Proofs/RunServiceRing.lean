import Kernel.Proofs.DmaRunRxReady
import Kernel.Proofs.RunServiceRead

namespace Kernel.Proofs.Direct.RunService
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Proofs.Checked.Ena
open scoped Service
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

openEnaInternals

abbrev History := Nat → ByteArray → Prop

structure Packet (P : History) (m : Ram) (c : RxCompletion) : Prop where
  small : c.id < 32
  nonempty : 0 < c.len
  fits : c.metadata.offset.toNat + c.len ≤ 2048
  data : ∃ f : ByteArray, f.size = c.len ∧ Payload m c.id c.metadata.offset.toNat f ∧
    (Ends c → P c.producer f)

def poolId (p : Nat × Array UInt8) := field ⟨p.2⟩ 4 2

def poolIds (d : Ena.Device) := d.ctrl.rxPool.map poolId

def queueState (h size : Nat) : IoQueue :=
  { cqBase := 0x1605000, sqBase := some 0x1606000, depth := 256, cqId := 1, cqLive := true,
    head := h + size, posted := h + 32 }

inductive Ordered : Nat → List RxCompletion → Prop
  | nil (p : Nat) : Ordered p []
  | cons {p : Nat} {c : RxCompletion} {cs : List RxCompletion} :
    c.producer = p → Ordered (p+1) cs → Ordered p (c :: cs)

variable {h r : Nat} {live xs ys : List RxCompletion} {m n : Ram}
  {d x : Ena.Device} {c : RxCompletion} {P Q : History}

theorem Ordered.first (o : Ordered h (c :: xs)) : c.producer = h := by
  cases o with | cons eq _ => exact eq

theorem Ordered.rest (o : Ordered h (c :: xs)) : Ordered (h+1) xs := by
  cases o with | cons _ next => exact next

theorem Ordered.append (o : Ordered h xs) (eq : c.producer = h + xs.length) :
    Ordered h (xs ++ [c]) := by
  induction o with
  | nil p => exact .cons eq (.nil _)
  | @cons p a as pos _ ih =>
    simp only [List.length_cons] at eq
    exact .cons pos (ih (by omega))

theorem Ordered.bounds (o : Ordered h (xs ++ ys)) (mem : c ∈ xs) :
    h ≤ c.producer ∧ c.producer < h + xs.length := by
  induction xs generalizing h with
  | nil => contradiction
  | cons a as ih =>
    rw [List.cons_append] at o
    rw [List.length_cons]
    rcases List.mem_cons.mp mem with eq | mem
    · rw [eq,o.first]
      omega
    · have e := ih o.rest mem
      omega

theorem Packet.frame (pkt : Packet P m c) (keep : Frame (RxPost.Buffer c.id) m n) :
    Packet P n c := by
  obtain ⟨f,len,bytes,orig⟩ := pkt.data
  exact ⟨pkt.small,pkt.nonempty,pkt.fits,
    f,len,bytes.frame pkt.small (by rw [len]; exact pkt.fits) keep,orig⟩

theorem Packet.map (pkt : Packet P m c) (imp : ∀ f, P c.producer f → Q c.producer f) :
    Packet Q m c := by
  obtain ⟨f,len,bytes,orig⟩ := pkt.data
  exact ⟨pkt.small,pkt.nonempty,pkt.fits,f,len,bytes,fun whole => imp f (orig whole)⟩

structure Ring (P : History) (h : Nat) (live : List RxCompletion)
    (d : Ena.Device) (m : Ram) : Prop where
  queue : d.rx = some (queueState h live.length)
  wires : RxPost.Wires d.ctrl.rxPool
  canonical : d.ctrl.pendingRx = none → d.ctrl.rxBacklog = []
  room : (live ++ waiting d).length ≤ 32
  ranks : Ordered h (live ++ waiting d)
  ids : ((live ++ waiting d).map RxCompletion.id ++ poolIds d).Nodup
  packets : ∀ c ∈ live ++ waiting d, Packet P m c
  entries : ∀ c ∈ live, Descriptor m c.producer c
  empty : Vacant m (h + live.length)

namespace Ring

theorem programmed (inv : Ring P h live d m) : RxPost.Programmed d := by
  refine ⟨inv.wires,?_⟩
  intro q hq
  obtain rfl := Option.some.inj (hq.symm.trans inv.queue)
  exact ⟨rfl,rfl⟩

theorem rxReady (inv : Ring P h live d m) : DmaRun.RxReady d := by
  refine ⟨inv.programmed,?_,?_⟩
  · intro c hc
    exact (inv.packets c (List.mem_append.mpr (.inr hc))).small
  · intro q hq
    obtain rfl := Option.some.inj (hq.symm.trans inv.queue)
    rfl

theorem sqBase (inv : Ring P h live d m) (q : IoQueue) (hq : d.rx = some q) :
    q.sqBase = some Layout.enaRxSqBase ∧ q.depth = 256 := by
  obtain rfl := Option.some.inj (hq.symm.trans inv.queue)
  exact ⟨rfl,rfl⟩

theorem initial (P : History) (queue : d.rx = some (queueState 0 0))
    (pending : d.ctrl.pendingRx = none) (backlog : d.ctrl.rxBacklog = [])
    (ids : (poolIds d).Nodup) (wires : RxPost.Wires d.ctrl.rxPool)
    (zero : ∀ i < 256, ramReadU32 m (BitVec.ofNat 64 (cqBase i)) = 0) :
    Ring P 0 [] d m := by
  have nil : waiting d = [] := by simp [waiting,pending,backlog]
  refine ⟨queue,wires,fun _ => backlog,?_,?_,?_,?_,by intro c hc; contradiction,.initial zero⟩
  · simp [nil]
  · rw [nil]; exact .nil _
  · simpa only [nil,List.nil_append,List.map_nil] using ids
  · simp [nil]

theorem count (inv : Ring P h live d m) :
    frontier d = h + (live ++ waiting d).length := by
  simp only [frontier,inv.queue,Option.map_some,Option.getD_some,queueState,
    waiting,List.length_append]
  omega

theorem rank (inv : Ring P h (c :: live) d m) : c.producer = h :=
  inv.ranks.first

theorem ready (inv : Ring P h live d m) : Ready m h ↔ live ≠ [] := by
  cases live with
  | nil =>
    have no := inv.empty h (Nat.le_refl _) (by simp)
    simp [no]
  | cons c cs =>
    have atHead := inv.entries c (List.mem_cons_self)
    rw [inv.rank] at atHead
    exact ⟨fun _ => by simp,fun _ => atHead.ready⟩

theorem current (inv : Ring P h (c :: live) d m) :
    Descriptor m h c ∧ Packet P m c := by
  have desc := inv.entries c List.mem_cons_self
  rw [inv.rank] at desc
  exact ⟨desc,inv.packets _ List.mem_cons_self⟩

theorem read (inv : Ring P h live d m) (hit : Ready m h) :
    ∃ c cs, live = c :: cs ∧ Descriptor m h c ∧ c.id < 32 ∧ 0 < c.len ∧
      c.metadata.offset.toNat + c.len ≤ 2048 ∧
      ∃ f : ByteArray, f.size = c.len ∧ Payload m c.id c.metadata.offset.toNat f ∧
        (Whole m h → P h f) := by
  cases live with
  | nil => exact False.elim (inv.ready.mp hit rfl)
  | cons c cs =>
    obtain ⟨desc,pkt⟩ := inv.current
    obtain ⟨f,len,bytes,source⟩ := pkt.data
    rw [inv.rank] at source
    exact ⟨c,cs,rfl,desc,pkt.small,pkt.nonempty,pkt.fits,
      f,len,bytes,fun whole => source (desc.whole.mp whole)⟩

theorem map (inv : Ring P h live d m)
    (imp : ∀ p, p < frontier d → ∀ f, P p f → Q p f) :
    Ring Q h live d m := by
  refine { inv with packets := ?_ }
  intro c mem
  have ord : Ordered h ((live ++ waiting d) ++ []) := by simpa using inv.ranks
  have bound := (ord.bounds mem).2
  exact (inv.packets c mem).map (imp _ (by rw [inv.count]; exact bound))

theorem keep (inv : Ring P h live d m)
    (cq : ∀ p, Frame (Entry p) m n)
    (buf : ∀ c ∈ live ++ waiting d, Frame (RxPost.Buffer c.id) m n) :
    Ring P h live d n := by
  refine { inv with
    entries := fun c hc => (inv.entries c hc).frame (cq _)
    packets := fun c hc => (inv.packets c hc).frame (buf _ hc)
    empty := ?_ }
  intro i lo hi ready
  unfold Ready at ready
  rw [owner_frame (cq i)] at ready
  exact inv.empty i lo hi ready

theorem frame (inv : Ring P h live d m) (mem : Frame RxRegion m n) :
    Ring P h live d n :=
  inv.keep (fun _ => mem.mono (fun _ ha => ha.region))
    (fun _ _ => mem.mono (fun _ ha => buffer_region ha))

theorem controller (inv : Ring P h live d m) (rx : x.rx = d.rx)
    (pool : x.ctrl.rxPool = d.ctrl.rxPool)
    (pending : x.ctrl.pendingRx = d.ctrl.pendingRx)
    (backlog : x.ctrl.rxBacklog = d.ctrl.rxBacklog) : Ring P h live x m := by
  have e : waiting x = waiting d := by rw [waiting,waiting,pending,backlog]
  refine ⟨rx.trans inv.queue,by rw [pool]; exact inv.wires,?_,?_,?_,?_,?_,inv.entries,inv.empty⟩
  · rw [pending,backlog]
    exact inv.canonical
  · rw [e]; exact inv.room
  · rw [e]; exact inv.ranks
  · rw [e,poolIds,pool]; exact inv.ids
  · rw [e]; exact inv.packets

end Ring

end Kernel.Proofs.Direct.RunService

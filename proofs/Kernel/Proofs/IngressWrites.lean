import Kernel.Proofs.RxPair
import Kernel.Proofs.IngressWritesIo
import Kernel.Proofs.ServiceSimulation

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RxPair
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Proofs.Checked.Ena
open RunIngress (Written LastWrite SameWrite ByteStep Delivered Live Generation MemoryStep)
open scoped Service
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {cfg : Ena.Config} {same other : Prop} {xs ys us vs : List DmaWrite}
  {x y : PlatformState} {m n : Ram} {o p : StepObs} {a : Addr}
  {b : PlatformState} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {accept : ByteArray → Bool} {g : Generation} {after : NicState}

abbrev CpuByte (x y : PlatformState) (m n : Ram) (a : Addr) : Prop :=
  peek m a = peek n a ∨ (peek m a = peek x.cpu.external a ∧ peek n a = peek y.cpu.external a)

def ByteMatch (xs ys : List DmaWrite) (a : Addr) : Prop :=
  (∃ v, LastWrite xs a v ∧ LastWrite ys a v) ∨
  ((∀ w ∈ xs, w.addr ≠ a) ∧ (∀ w ∈ ys, w.addr ≠ a))

namespace ByteMatch

omit [Kernel.Proofs.NetworkConfig] in
theorem of_eq (h : xs = ys) (a : Addr) : ByteMatch xs ys a := by
  subst ys
  by_cases hit : Written {deviceJournal := xs} a
  · obtain ⟨v,last⟩ := RunIngress.written_last hit
    exact .inl ⟨v,last,last⟩
  · have miss : ∀ w ∈ xs, w.addr ≠ a := fun w hw ha => hit ⟨w,hw,ha⟩
    exact .inr ⟨miss,miss⟩

omit [Kernel.Proofs.NetworkConfig] in
private theorem before {v : UInt8} (last : LastWrite us a v) (xs : List DmaWrite) :
    LastWrite (xs ++ us) a v := by
  obtain ⟨pre,c,post,rfl,free⟩ := last
  exact ⟨xs ++ pre,c,post,(List.append_assoc ..).symm,free⟩

omit [Kernel.Proofs.NetworkConfig] in
private theorem append_free {v : UInt8} (last : LastWrite xs a v) (free : ∀ w ∈ us, w.addr ≠ a) :
    LastWrite (xs ++ us) a v := by
  obtain ⟨pre,c,post,rfl,miss⟩ := last
  refine ⟨pre,c,post ++ us,List.append_assoc ..,?_⟩
  intro w hw
  exact (List.mem_append.mp hw).elim (miss w) (free w)

omit [Kernel.Proofs.NetworkConfig] in
theorem prepend_of_hit (h : ByteMatch us vs a) (hit : ∃ w ∈ us, w.addr = a)
    (xs ys : List DmaWrite) : ByteMatch (xs ++ us) (ys ++ vs) a := by
  rcases h with ⟨v,l,r⟩ | ⟨free,_⟩
  · exact .inl ⟨v,before l xs,before r ys⟩
  · obtain ⟨w,hw,ha⟩ := hit
    exact False.elim (free w hw ha)

omit [Kernel.Proofs.NetworkConfig] in
theorem append (pre : ByteMatch xs ys a) (post : ByteMatch us vs a) :
    ByteMatch (xs ++ us) (ys ++ vs) a := by
  rcases post with ⟨v,l,r⟩ | ⟨l,r⟩
  · exact .inl ⟨v,before l xs,before r ys⟩
  rcases pre with ⟨v,u,t⟩ | ⟨u,t⟩
  · exact .inl ⟨v,append_free u l,append_free t r⟩
  · exact .inr ⟨fun w hw => (List.mem_append.mp hw).elim (u w) (l w),
      fun w hw => (List.mem_append.mp hw).elim (t w) (r w)⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem fresh (h : ByteMatch o.deviceJournal p.deviceJournal a) (hit : Written o a) :
    SameWrite o p a := by
  obtain ⟨w,hw,ha⟩ := hit
  exact h.resolve_right (fun free => free.1 w hw ha)

omit [Kernel.Proofs.NetworkConfig] in
theorem step (h : ByteMatch o.deviceJournal p.deviceJournal a)
    (ram : ¬ Written o a → CpuByte x y m n a) : ByteStep x y m n o p a := by
  rcases h with hit | ⟨l,r⟩
  · exact .inl hit
  · have miss : ¬ Written o a := fun ⟨w,hw,ha⟩ => l w hw ha
    exact .inr ⟨miss,fun ⟨w,hw,ha⟩ => r w hw ha,ram miss⟩

end ByteMatch

def IoMatch (xs ys : List DmaWrite) : Prop :=
  ∀ a, ¬ IngressHashByte a → ByteMatch xs ys a

omit [Kernel.Proofs.NetworkConfig] in
theorem IoMatch.of_eq (h : xs = ys) : IoMatch xs ys :=
  fun a _ => ByteMatch.of_eq h a

namespace Aligned

omit [Kernel.Proofs.NetworkConfig] in
theorem weaken (h : Aligned cfg same xs ys) (imp : other → same) :
    Aligned cfg other xs ys := by
  induction h with
  | nil => exact .nil
  | cons agree _ ih =>
    exact .cons (agree.imp_right fun d => ⟨fun ho => d.1 (imp ho),d.2⟩) ih

omit [Kernel.Proofs.NetworkConfig] in
theorem compare (h : Aligned cfg same xs ys)
    (agree : ∀ u ∈ xs, ∀ v, (u,v) ∈ xs.zip ys → u.addr = a →
      ¬ same → Varies cfg u.cause a → u.value = v.value) :
    ByteMatch xs ys a := by
  induction h with
  | nil => exact .inr ⟨by simp,by simp⟩
  | @cons c b v w xs ys eq _ ih =>
    have tail := ih (fun u hu t ht =>
      agree u (List.mem_cons.mpr (.inr hu)) t (List.mem_cons.mpr (.inr ht)))
    apply ByteMatch.append (xs := [⟨c,b,v⟩]) (ys := [⟨c,b,w⟩]) _ tail
    by_cases ha : b = a
    · subst b
      have values : v = w := eq.elim id (fun d =>
        agree ⟨c,a,v⟩ (List.mem_cons.mpr (.inl rfl)) ⟨c,a,w⟩
          (List.mem_cons.mpr (.inl rfl)) rfl d.1 d.2)
      subst w
      exact .inl ⟨v,⟨[],c,[],rfl,by simp⟩,⟨[],c,[],rfl,by simp⟩⟩
    · exact .inr ⟨by simp [ha],by simp [ha]⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem matchAt (h : Aligned cfg same xs ys)
    (safe : ¬ same → ∀ w ∈ xs, w.addr = a → ¬ Varies cfg w.cause a) :
    ByteMatch xs ys a :=
  h.compare fun w hw _ _ ha diff varies => False.elim (safe diff w hw ha varies)

omit [Kernel.Proofs.NetworkConfig] in
theorem fresh (h : Aligned cfg same o.deviceJournal p.deviceJournal)
    (eq : same) (hit : Written o a) : SameWrite o p a :=
  (h.matchAt (fun diff => False.elim (diff eq))).fresh hit

end Aligned

def BufferByte (cfg : Ena.Config) (id : Nat) (a : Addr) : Prop :=
  id < 32 ∧ ∃ off < 2048, a = BitVec.ofNat 64 (cfg.dmaBase + 0x10000 + id * 2048 + off)

omit [Kernel.Proofs.NetworkConfig] in
theorem BufferByte.not_hash {id : Nat} (loc : BufferByte cfg id a)
    (dma : cfg.dma = c6iMetalLayout.nicDma) : ¬ IngressHashByte a := by
  obtain ⟨hid,off,hoff,rfl⟩ := loc
  have base : cfg.dmaBase = 0x1600000 := by rw [Ena.Config.dmaBase,dma]; rfl
  rintro ⟨_,hi,_⟩
  rw [base,addr_nat (by omega)] at hi
  change _ < 0x1606000 at hi
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem Varies.in_buffer {c : DmaCause} {id : Nat} (v : Varies cfg c a)
    (dma : cfg.dma = c6iMetalLayout.nicDma) (loc : BufferByte cfg id a) :
    ∃ pos, c = .payload pos id ∨ c = .bufferOnly pos id := by
  obtain ⟨hid,off,hoff,eq⟩ := loc
  have base : cfg.dmaBase = 0x1600000 := by rw [Ena.Config.dmaBase,dma]; rfl
  cases v with
  | @payload pos j i hj hi =>
    rw [base,addr_eq,addr_nat (by omega),addr_nat (by omega)] at eq
    exact ⟨pos,.inl (by rw [show j = id by omega])⟩
  | @bufferOnly pos j i hj hi =>
    rw [base,addr_eq,addr_nat (by omega),addr_nat (by omega)] at eq
    exact ⟨pos,.inr (by rw [show j = id by omega])⟩
  | rss hj =>
    rw [base,addr_eq,addr_nat (by omega),addr_nat (by omega)] at eq
    omega

def Quiet (xs : List DmaWrite) (id : Nat) (a : Addr) : Prop :=
  ∀ w ∈ xs, w.addr = a → ∀ pos, ¬ (w.cause = .payload pos id ∨ w.cause = .bufferOnly pos id)

omit [Kernel.Proofs.NetworkConfig] in
theorem Aligned.buffer {id : Nat} (h : Aligned cfg same xs ys)
    (dma : cfg.dma = c6iMetalLayout.nicDma) (loc : BufferByte cfg id a)
    (quiet : ¬ same → Quiet xs id a) : ByteMatch xs ys a := by
  apply h.matchAt
  intro diff w hw ha varies
  obtain ⟨pos,cause⟩ := varies.in_buffer dma loc
  exact quiet diff w hw ha pos cause

variable {w : InitialWorld} {rx : RunIngress.Rx} {d f : Ena.Device} {l r : Ram}

theorem async_aligned (h : RunIngress.Handling w e rx) (k : Nat)
    (targets : RxPost.Targets cfg d) (dev : d.nonHash = f.nonHash) :
    Aligned cfg (e.rxFrames k = rx k)
      (Kernel.Proofs.Checked.Ena.deliverAsyncRx cfg d l (e.rxFrames k) (e.nicInput k)).journal
      (Kernel.Proofs.Checked.Ena.deliverAsyncRx cfg f r (rx k) (e.nicInput k)).journal :=
  (async_coupled (e.nicInput k) dev (handling h k)).journal.aligned targets

theorem async_outside (h : RunIngress.Handling w e rx) (k : Nat)
    (targets : RxPost.Targets cfg d) (dev : d.nonHash = f.nonHash) (dma : cfg.dma = c6iMetalLayout.nicDma)
    (io : IoMatch xs ys)
    (left : o.deviceJournal = xs ++
      (Kernel.Proofs.Checked.Ena.deliverAsyncRx cfg d l (e.rxFrames k) (e.nicInput k)).journal)
    (right : p.deviceJournal = ys ++
      (Kernel.Proofs.Checked.Ena.deliverAsyncRx cfg f r (rx k) (e.nicInput k)).journal)
    (ha : ¬ RunIngress.Excluded a) (ram : ¬ Written o a → CpuByte x y m n a) :
    ByteStep x y m n o p a := by
  apply ByteMatch.step _ ram
  rw [left,right]
  exact (io a (fun rss => ha (.inr (.inr rss)))).append
    ((async_aligned h k targets dev).matchAt (fun _ _ _ _ v => ha (v.excluded dma)))

openEnaInternals

omit [Kernel.Proofs.NetworkConfig] in
private theorem scratch_frames (s : Kernel.Proofs.Checked.Ena.Step cfg m) (z : RxWrite) :
    (writeRxBuffer s z).rxFrames = s.rxFrames := by
  have bytes (a : Nat) (data : ByteArray) (c : DmaCause) :
      (putBytes s a data c).rxFrames = s.rxFrames := by
    unfold putBytes
    generalize List.range data.size = js
    induction js generalizing s with
    | nil => rfl
    | cons j js ih =>
      rw [List.foldl_cons,ih]
      dsimp only [putByte]
      split <;> rfl
  simp only [writeRxBuffer,Id.run,pure]
  split
  · rfl
  · split
    · split
      · split
        · rfl
        · exact bytes _ _ _
      · rfl
    · rfl

omit [Kernel.Proofs.NetworkConfig] in
private theorem bind_result {α β : Type} {x : Option α} {f : α → Option β} {t : β}
    (h : (x >>= f) = some t) : ∃ u, f u = some t := by
  cases x with
  | none => contradiction
  | some u => exact ⟨u,h⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem async_input {i : Ena.Input} {input : Option ByteArray} {frame : ByteArray}
    (mem : frame ∈ (Kernel.Proofs.Checked.Ena.deliverAsyncRx cfg d m input i).rxFrames) :
    input = some frame := by
  have scratch (s : Kernel.Proofs.Checked.Ena.Step cfg m) (zs : List RxWrite) :
      (zs.foldl writeRxBuffer s).rxFrames = s.rxFrames := by
    induction zs generalizing s with
    | nil => rfl
    | cons z zs ih => rw [List.foldl_cons,ih,scratch_frames]
  have empty : (i.rxWrites.foldl writeRxBuffer (start cfg d m)).rxFrames = [] :=
    scratch _ _
  unfold Kernel.Proofs.Checked.Ena.deliverAsyncRx at mem
  generalize i.rxWrites.foldl writeRxBuffer (start cfg d m) = s at empty mem
  cases input with
  | none => simp [empty] at mem
  | some u =>
    change frame ∈ ((receive i s u).getD s).rxFrames at mem
    cases hs : receive i s u with
    | none => simp [hs,empty] at mem
    | some t =>
      rw [hs] at mem
      change frame ∈ t.rxFrames at mem
      unfold receive at hs
      obtain ⟨_,hs⟩ := bind_result hs
      cases action : i.rxAction u <;> rw [action] at hs
      · obtain rfl := Option.some.inj hs
        simp [empty] at mem
      · obtain ⟨_,hs⟩ := bind_result hs
        obtain rfl := Option.some.inj hs
        simp [scratch_frames,empty] at mem
      · obtain ⟨_,hs⟩ := bind_result hs
        obtain rfl := Option.some.inj hs
        exact congrArg some (List.mem_singleton.mp mem).symm
      · obtain ⟨_,hs⟩ := bind_result hs
        obtain rfl := Option.some.inj hs
        exact congrArg some (List.mem_singleton.mp mem).symm

theorem async_fresh (h : RunIngress.Handling w e rx) (k : Nat)
    (dev : d.nonHash = f.nonHash) (io : IoMatch xs ys)
    (left : o.deviceJournal = xs ++
      (Kernel.Proofs.Checked.Ena.deliverAsyncRx cfg d l (e.rxFrames k) (e.nicInput k)).journal)
    (right : p.deviceJournal = ys ++
      (Kernel.Proofs.Checked.Ena.deliverAsyncRx cfg f r (rx k) (e.nicInput k)).journal)
    (frames : o.rxFrames = (Kernel.Proofs.Checked.Ena.deliverAsyncRx cfg d l (e.rxFrames k) (e.nicInput k)).rxFrames)
    (new : Delivered (RunIngress.accept w) k o a g)
    (origin : ⟨.payload g.pos g.id,a,g.value⟩ ∈ xs → ¬ IngressHashByte a) :
    SameWrite o p a := by
  obtain ⟨frame,mem,ok⟩ := new.2.1
  rw [frames] at mem
  have eq := (async_accepted (cfg := cfg) (m := l) (n := r) h k dev (async_input mem) ok).2
  have matched := ByteMatch.of_eq eq a
  have hit := new.2.2
  rw [left] at hit
  apply ByteMatch.fresh _ new.written
  rw [left,right]
  rcases List.mem_append.mp hit with pre | post
  · exact (io a (origin pre)).append matched
  · exact matched.prepend_of_hit ⟨_,post,rfl⟩ xs ys

theorem async_memoryStep (h : RunIngress.Handling w e rx) (k : Nat)
    (targets : RxPost.Targets cfg d) (dev : d.nonHash = f.nonHash) (dma : cfg.dma = c6iMetalLayout.nicDma)
    (io : IoMatch xs ys)
    (left : o.deviceJournal = xs ++
      (Kernel.Proofs.Checked.Ena.deliverAsyncRx cfg d l (e.rxFrames k) (e.nicInput k)).journal)
    (right : p.deviceJournal = ys ++
      (Kernel.Proofs.Checked.Ena.deliverAsyncRx cfg f r (rx k) (e.nicInput k)).journal)
    (frames : o.rxFrames = (Kernel.Proofs.Checked.Ena.deliverAsyncRx cfg d l (e.rxFrames k) (e.nicInput k)).rxFrames)
    (cpu : ∀ a, ¬ RunIngress.Excluded a → ¬ Written o a → CpuByte x y m n a)
    (origin : ∀ a g, Delivered (RunIngress.accept w) k o a g → ¬ RxBufferPosted after g.id →
      ⟨.payload g.pos g.id,a,g.value⟩ ∈ xs → ¬ IngressHashByte a)
    (old : ∀ a g, Live (RunIngress.accept w) e sig b k a g →
      ¬ Kernel.Proofs.Checked.RxBufferPostedMidStep e (raiseSignal (sig k) x) g.id → ¬ RxBufferPosted after g.id →
      (¬ Written o a → CpuByte x y m n a) ∧ BufferByte cfg g.id a ∧
      (e.rxFrames k ≠ rx k →
        Quiet (Kernel.Proofs.Checked.Ena.deliverAsyncRx cfg d l (e.rxFrames k) (e.nicInput k)).journal g.id a)) :
    MemoryStep (RunIngress.accept w) e sig b k x y m n o p after := by
  constructor
  · intro a ha
    exact async_outside h k targets dev dma io left right ha (cpu a ha)
  · intro a g new free
    exact async_fresh h k dev io left right frames new (origin a g new free)
  · intro a g live mid free
    obtain ⟨ram,loc,quiet⟩ := old a g live mid free
    apply ByteMatch.step _ ram
    rw [left,right]
    exact (io a (loc.not_hash dma)).append ((async_aligned h k targets dev).buffer dma loc quiet)

theorem complete_memoryStep {t u : BusCpu} (h : RunIngress.Handling w e rx)
    (left : BusStep e (raiseSignal (sig k) x) t)
    (ix : x.stepNum = k) (iy : y.stepNum = k)
    (config : y.nic.cfg = x.nic.cfg) (dma : x.nic.cfg.dma = c6iMetalLayout.nicDma) :
    let l := complete e (raiseSignal (sig k) x) t
    let r := complete (RunIngress.withRx e rx) (raiseSignal (sig k) y) u
    let s := applyBar0Writes x.nic.cfg x.nic.dev t.external.ram (e.nicInput k)
    let z := applyBar0Writes x.nic.cfg y.nic.dev u.external.ram (e.nicInput k)
    let suffix := (Kernel.Proofs.Checked.Ena.deliverAsyncRx x.nic.cfg s.nic s.ram (e.rxFrames k) (e.nicInput k)).journal
    RxPost.Targets x.nic.cfg s.nic →
    s.nic.nonHash = z.nic.nonHash →
    IoMatch s.journal z.journal →
    (∀ a, ¬ RunIngress.Excluded a → ¬ Written l.2 a → CpuByte x y t.external.ram u.external.ram a) →
    (∀ a g, Live (RunIngress.accept w) e sig b k a g →
      ¬ Kernel.Proofs.Checked.RxBufferPostedMidStep e (raiseSignal (sig k) x) g.id → ¬ RxBufferPosted l.1.nic g.id →
      (¬ Written l.2 a → CpuByte x y t.external.ram u.external.ram a) ∧ BufferByte x.nic.cfg g.id a) →
    (e.rxFrames k ≠ rx k → ∀ wr ∈ suffix, ∀ pos id,
      wr.cause = .payload pos id ∨ wr.cause = .bufferOnly pos id → s.nic.rxPoolHasId id = true) →
    MemoryStep (RunIngress.accept w) e sig b k x y t.external.ram u.external.ram l.2 r.2 l.1.nic := by
  intro l r s z suffix targets dev io cpu old posted
  have xl := raised_fields (sig k) x
  have yr := raised_fields (sig k) y
  have kl := xl.2.2.1.trans ix
  have kr := yr.2.2.1.trans iy
  refine async_memoryStep (l := s.ram) (r := z.ram) h k targets dev dma io ?_ ?_ ?_ cpu ?_ ?_
  · simp only [l,complete,Kernel.Proofs.Checked.Platform.deviceJournal,xl.1,kl]
    rfl
  · simp only [r,complete,Kernel.Proofs.Checked.Platform.deviceJournal,RunIngress.withRx,yr.1,kr,config]
    rfl
  · simp only [l,complete,xl.1,kl]
    rfl
  · intro a g _ _ hit
    exact False.elim (io_no_payload hit)
  · intro a g live mid free
    obtain ⟨ram,loc⟩ := old a g live mid free
    refine ⟨ram,loc,?_⟩
    intro diff wr hw _ pos cause
    apply mid
    apply (RunIngress.posted_iff left g.id).mpr
    rw [xl.1,kl]
    exact posted diff wr hw pos g.id cause

end Kernel.Proofs.Direct.RxPair

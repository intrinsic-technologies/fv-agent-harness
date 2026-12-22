import Harness.Proofs.ServiceDecodeHistoryTable
set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000
namespace JobChannel.HTTPS.Agent.ServiceElf.Decode
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness
open ToolsArgs (slotSP savedMemory libSpill writePrefix)
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u v : X86.State σ} {m m' : σ} {i j k a stop pc : Nat} {x : Word}
  {raw buf bs xs ys : Bytes} {chunks : List Bytes}

structure HistoryArgs (s : X86.State σ) : Prop where
  loaded : Loaded s.external
  room : FrameRoom s
  target : (stackTop s).toNat < memoryLimit σ
  input : gpr s 7 = 0x100fe7db0
  low : 0x100466740 ≤ (gpr s 2).toNat
  high : (gpr s 2).toNat + (dword s 1).toNat ≤ 0x100866740

def LocalWrites (s : X86.State σ) (n j : Nat) :=
  ((stackPtr s).toNat ≤ j+72 ∧ j+48 < (stackPtr s).toNat) ∨
  SpanAt (gpr s 2) n j

def HistoryWrites (s : X86.State σ) (n j : Nat) :=
  Spills s 9 j ∨ SpanAt (gpr s 2) n j

structure AtHistory (s t : X86.State σ) (pc : Nat) (bs : Bytes) : Prop
    extends Binary.Site historyCode t pc where
  args : HistoryArgs s
  path : Walk s t
  delta : Changed (savedMemory s 6) t.external (LocalWrites s bs.length)
  sp : stackPtr t = slotSP s 7
  output : gpr t 3 = bump (gpr s 2) bs.length
  bytes : Resident t.external (gpr s 2) bs
  size : bs.length ≤ (dword s 1).toNat

structure HistoryDone (s t : X86.State σ) (bs : Bytes) : Prop where
  result : Back s t t.external (BitVec.ofNat 64 bs.length)
  delta : Changed s.external t.external (HistoryWrites s bs.length)
  bytes : Resident t.external (gpr s 2) bs
  size : bs.length ≤ (dword s 1).toNat
  privateData : ∀ x : Word, PrivateByte x.toNat →
    PhysicalMemory.read t.external x = PhysicalMemory.read s.external x

theorem AtHistory.later (p : AtHistory s t i bs) (q : Cursor historyCode t u j)
    (sp : gpr u 4 = gpr t 4) (dst : gpr u 3 = gpr t 3) : AtHistory s u j bs :=
  ⟨q.toSite,p.args,p.path.join q.path,q.mem.symm ▸ p.delta,sp.trans p.sp,
    dst.trans p.output,q.mem.symm ▸ p.bytes,p.size⟩

theorem AtHistory.dest (p : AtHistory s t i bs) :
    (gpr t 3).toNat = (gpr s 2).toNat + bs.length := by
  have := p.args.high
  have := p.size
  rw [p.output,bump_nat _ _ (by omega)]

theorem AtHistory.frame (p : AtHistory s t i bs) :
    (stackPtr t).toNat = (stackPtr s).toNat - 56 := by
  rw [p.sp,p.args.room.sp 7 (by decide)]

theorem HistoryArgs.disjoint (h : HistoryArgs s) (size : bs.length ≤ (dword s 1).toNat)
    (w : HistoryWrites s bs.length j) : ¬ PrivateByte j := by
  obtain ⟨low,top⟩ := h.room
  have := h.low
  have := h.high
  unfold PrivateByte
  unfold HistoryWrites Spills SpanAt at w
  omega

variable [Separate σ]

theorem AtHistory.total (p : AtHistory s t pc bs) :
    Changed s.external t.external (HistoryWrites s bs.length) := by
  exact ((changeSaved p.args.room 6 (by decide)).widen (by intro j h; left; unfold Spills at *; omega)).trans
    (p.delta.widen (by intro j h; rcases h with h | h; left; unfold Spills; omega; right; exact h))

theorem AtHistory.loaded (p : AtHistory s t pc bs) : Loaded t.external :=
  p.total.live p.args.loaded

theorem AtHistory.field (p : AtHistory s t pc bs)
    (range : 0x1008a7744 ≤ x.toNat ∧ x.toNat+4 ≤ 0x100de79a4)
    (h : field32 s.external x i) : memLoad t.external x 32 = BitVec.ofNat 32 i := by
  obtain ⟨low,top⟩ := p.args.room
  have := p.args.high
  have := p.size
  exact (p.total.load _ _ (by omega) (by unfold HistoryWrites Spills SpanAt; intros; omega)).trans h

theorem AtHistory.cell (p : AtHistory s t pc bs) {k : Nat}
    (small : i ≤ 65536) (offset : k ≤ 16)
    (h : field32 s.external (Decode.cell i k) j) :
    memLoad t.external (Decode.cell i k) 32 = BitVec.ofNat 32 j :=
  p.field (by rw [cell_nat small offset]; omega) h

theorem AtHistory.finish [StackModel σ] (p : AtHistory s t 0x4090 bs)
    (size : dword t 15 = BitVec.ofNat 32 bs.length) : ∃ u, HistoryDone s u bs := by
  obtain ⟨a,pa,ga⟩ := x4090 p.toSite.start
  obtain ⟨b,pb,gb⟩ := x4093 pa
  have layout := restore p.args.room p.args.loaded p.args.target p.delta (by
    have := p.args.high
    have := p.size
    obtain ⟨low,top⟩ := p.args.room
    unfold LocalWrites SpanAt; intros; omega)
  have h : Exiting historyCode s b 0x4097 6 t.external (BitVec.ofNat 64 bs.length) := by
    refine ⟨pb.toSite,p.path.join pb.path,pb.mem,?_,by intros; omega,?_⟩
    · change gpr b 4 = _
      rw [gb,ga]
      change stackPtr t + 8 = _
      rw [p.sp,slotSP,BitVec.sub_add_cancel]
    · rw [gb,ga,size]
      change (BitVec.ofNat 32 bs.length).setWidth 64 = _
      have := p.size
      have := (dword s 1).isLt
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth,BitVec.toNat_ofNat]
      omega
  obtain ⟨u,h⟩ := historyRestore layout h
  have d : Changed s.external u.external (HistoryWrites s bs.length) := h.mem.symm ▸ p.total
  refine ⟨u,?_,d,h.mem.symm ▸ p.bytes,p.size,?_⟩
  · rw [h.mem]; exact h
  · exact fun _ outside => d.keep _ (fun w => p.args.disjoint p.size w outside)

theorem historyEnter [StackModel σ] (h : Binary.Site historyCode s 0x3fbe)
    (args : HistoryArgs s) :
    ∃ t, AtHistory s t 0x3fcf [] ∧ ∀ j, j ≠ 3 → j ≠ 4 → j ≠ 5 → gpr t j = gpr s j := by
  have layout := savedLayout args.room args.loaded args.target historyFound
  obtain ⟨a,pa,_⟩ := historySave layout h
  have current : Loaded a.external := pa.mem.symm ▸ (changeSaved args.room 6 (by decide)).live args.loaded
  have ptr : pushAddr a = slotSP s 7 := by rw [pushAddr,pa.sp]; rfl
  have atPtr : (pushAddr a).toNat = (stackPtr s).toNat - 56 := by
    rw [ptr,args.room.sp 7 (by decide)]
  obtain ⟨low,high⟩ := args.room
  obtain ⟨b,w⟩ := x3fcb pa.toSite (current.write (.inr (.inl (by omega))))
  have d : Changed (savedMemory s 6) b.external (LocalWrites s 0) := by
    rw [w.mem,pa.mem]
    exact (change _ _ _ (by omega)).widen (by unfold SpanAt LocalWrites; intros; omega)
  have atB : Binary.Site historyCode b 0x3fcc :=
    ⟨w.ready,w.rip,h.wide,(d.live ((changeSaved args.room 6 (by decide)).live args.loaded)).code historyFound⟩
  obtain ⟨t,pt,gt⟩ := x3fcc atB.start
  refine ⟨t,⟨pt.toSite,args,(pa.path.path.join (walk_one w.step)).join pt.path,pt.mem.symm ▸ d,
    ?_,?_,Resident.nil,Nat.zero_le _⟩,?_⟩
  · change gpr t 4 = _
    rw [gt]; exact w.sp.trans ptr
  · rw [gt]
    change gpr b 2 = bump (gpr s 2) 0
    rw [bump_zero,w.keep 2 (by decide),pa.keep 2 (by decide) (by decide)]
  · intro r h3 h4 h5
    rw [gt,setReg,ite_eq_right h3,w.keep r (by simpa using h4),pa.keep r h4 h5]

end JobChannel.HTTPS.Agent.ServiceElf.Decode

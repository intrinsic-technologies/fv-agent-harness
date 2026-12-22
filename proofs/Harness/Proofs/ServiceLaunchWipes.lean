import Harness.Proofs.ServiceLaunchCopy
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Launch.Machine
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u origin : X86.State σ}

open Kernel.Spec.Elf

variable [DataModel σ] [Separate σ] {i n depth : Nat} {vs : List Word}

abbrev keyAddr := bump dstAddr 12

structure PageZero (origin : X86.State σ) (depth : Nat) (vs : List Word) (i : Nat)
    (s : X86.State σ) : Prop where
  pos : Frame s (loopAt 0x1946 0x1956 4096 i) depth vs
  keep : Keep origin s [7]
  idx : gpr s 7 = BitVec.ofNat 64 i

theorem pageClear (h : Frame s 0x1944 depth vs) (ptr : gpr s 6 = srcAddr)
    (space : WritableRange s srcAddr 4096) (away : srcEnd ≤ (stackPtr s).toNat) :
    ∃ t, StartupPath s t ∧ Frame t 0x1956 depth vs ∧ Keep s t [7] ∧
      Binary.Change s t srcAddr.toNat (srcAddr.toNat+4096) ∧
      Contains t.external srcAddr 4096 (fun _ => 0) := by
  obtain ⟨a,ha,ga⟩ := at1944 (beginCursor (h.site consumePin))
  have keep : Keep s a [7] := by
    intro r hr
    rw [ga,setReg,ite_eq_right (by simpa using hr)]
  have init : PageZero s depth vs 0 a := ⟨h.advance ha (keep 4 (by decide)),keep,
    by rw [ga,BitVec.xor_self]; rfl⟩
  have room := space.move (Binary.Change.still (lo := 0) (hi := 0) ha.mem)
  suffices step : ∀ i, i < 4096 → ∀ b, PageZero s depth vs i b →
      Binary.Change a b srcAddr.toNat (srcAddr.toNat+i) → WritableRange b srcAddr 4096 →
      ∃ t, StartupByte b t (bump srcAddr i) 0 ∧ PageZero s depth vs (i+1) t by
    obtain ⟨t,path,post,ch,values⟩ := series (fun _ => 0) _ room init step
    exact ⟨t,ha.route.join path,post.pos,post.keep,(Binary.Change.still ha.mem).then ch,values⟩
  intro i lt b inv _ space'
  have pos := inv.pos
  rw [loopAt,ite_eq_right (Nat.ne_of_lt lt)] at pos
  have eq : gpr b 6 + (gpr b 7 <<< 0) + 0 = bump srcAddr i := by
    rw [inv.keep 6 (by decide),ptr,inv.idx,BitVec.shiftLeft_zero]; exact BitVec.add_zero _
  obtain ⟨c,w⟩ := at1946 (pos.site consumePin) (by rw [eq]; exact space'.bytes _ lt)
  rw [eq] at w
  have q := pos.afterByte w.toPutByte space' lt (by decide)
    (.inl (by rw [show stackPtr b = stackPtr s from inv.keep 4 (by decide)]
              exact Nat.le_trans (by decide) away))
  obtain ⟨d,hd,gd⟩ := at194a (beginCursor (q.site consumePin))
  obtain ⟨e,he,ge,f⟩ := at194d hd
  obtain ⟨t,ht,gt⟩ := at1954 he
  have next : gpr d 7 = BitVec.ofNat 64 (i+1) := by
    rw [gd,w.regs]
    change gpr b 7 + 1 = _
    rw [inv.idx]; exact (BitVec.ofNat_add _ _).symm
  rw [f,next,show (4096 : Word) = BitVec.ofNat 64 4096 by rfl,
    branchAt 0x1946 0x1956 4096 _ lt (by decide)] at ht
  refine ⟨t,writtenByte (beginCursor (pos.site consumePin)) w ht rfl (by rw [space'.address lt]; exact Nat.le_trans (by decide) (Nat.le_add_right _ _)),⟨q.advance ht (by
    change gpr t 4 = _; rw [gt,ge,gd]; rfl),?_,by rw [gt,ge]; exact next⟩⟩
  intro r hr
  rw [gt,ge,gd,w.regs,setReg,ite_eq_right (by simpa using hr),inv.keep r hr]

structure TokenZero (origin : X86.State σ) (depth : Nat) (vs : List Word) (i : Nat)
    (s : X86.State σ) : Prop where
  pos : Frame s (loopAt 0x1975 0x1984 1024 i) depth vs
  keep : Keep origin s [0]
  idx : gpr s 0 = BitVec.ofNat 64 i

theorem keyClear (h : Frame s 0x1973 depth vs) (ptr : gpr s 7 = keyAddr)
    (space : WritableRange s keyAddr 1024) (away : srcEnd ≤ (stackPtr s).toNat) :
    ∃ t, StartupPath s t ∧ Frame t 0x1984 depth vs ∧ Keep s t [0] ∧
      Binary.Change s t keyAddr.toNat (keyAddr.toNat+1024) ∧
      Contains t.external keyAddr 1024 (fun _ => 0) := by
  obtain ⟨a,ha,ga⟩ := at1973 (beginCursor (h.site consumePin))
  have keep : Keep s a [0] := by
    intro r hr
    rw [ga,setReg,ite_eq_right (by simpa using hr)]
  have init : TokenZero s depth vs 0 a := ⟨h.advance ha (keep 4 (by decide)),keep,
    by rw [ga,BitVec.xor_self]; rfl⟩
  have room := space.move (Binary.Change.still (lo := 0) (hi := 0) ha.mem)
  suffices step : ∀ i, i < 1024 → ∀ b, TokenZero s depth vs i b →
      Binary.Change a b keyAddr.toNat (keyAddr.toNat+i) → WritableRange b keyAddr 1024 →
      ∃ t, StartupByte b t (bump keyAddr i) 0 ∧ TokenZero s depth vs (i+1) t by
    obtain ⟨t,path,post,ch,values⟩ := series (fun _ => 0) _ room init step
    exact ⟨t,ha.route.join path,post.pos,post.keep,(Binary.Change.still ha.mem).then ch,values⟩
  intro i lt b inv _ space'
  have pos := inv.pos
  rw [loopAt,ite_eq_right (Nat.ne_of_lt lt)] at pos
  have eq : gpr b 7 + (gpr b 0 <<< 0) + 0 = bump keyAddr i := by
    rw [inv.keep 7 (by decide),ptr,inv.idx,BitVec.shiftLeft_zero]; exact BitVec.add_zero _
  obtain ⟨c,w⟩ := at1975 (pos.site consumePin) (by rw [eq]; exact space'.bytes _ lt)
  rw [eq] at w
  have q := pos.afterByte w.toPutByte space' lt (by decide)
    (.inl (by rw [show stackPtr b = stackPtr s from inv.keep 4 (by decide)]
              exact Nat.le_trans (by decide) away))
  obtain ⟨d,hd,gd⟩ := at1979 (beginCursor (q.site consumePin))
  obtain ⟨e,he,ge,f⟩ := at197c hd
  obtain ⟨t,ht,gt⟩ := at1982 he
  have next : gpr d 0 = BitVec.ofNat 64 (i+1) := by
    rw [gd,w.regs]
    change gpr b 0 + 1 = _
    rw [inv.idx]; exact (BitVec.ofNat_add _ _).symm
  rw [f,next,show (1024 : Word) = BitVec.ofNat 64 1024 by rfl,
    branchAt 0x1975 0x1984 1024 _ lt (by decide)] at ht
  refine ⟨t,writtenByte (beginCursor (pos.site consumePin)) w ht rfl (by rw [space'.address lt]; exact Nat.le_trans (by decide) (Nat.le_add_right _ _)),⟨q.advance ht (by
    change gpr t 4 = _; rw [gt,ge,gd]; rfl),?_,by rw [gt,ge]; exact next⟩⟩
  intro r hr
  rw [gt,ge,gd,w.regs,setReg,ite_eq_right (by simpa using hr),inv.keep r hr]

structure RejectZero (origin : X86.State σ) (depth : Nat) (vs : List Word) (i : Nat)
    (s : X86.State σ) : Prop where
  pos : Frame s (loopAt 0x1a0c 0x1a1c 1036 i) depth vs
  keep : Keep origin s [1]
  idx : gpr s 1 = BitVec.ofNat 64 i

theorem rejectClear (h : Frame s 0x1a0a depth vs) (ptr : gpr s 2 = dstAddr)
    (space : WritableRange s dstAddr 1036) (away : srcEnd ≤ (stackPtr s).toNat) :
    ∃ t, StartupPath s t ∧ Frame t 0x1a1c depth vs ∧ Keep s t [1] ∧
      Binary.Change s t dstAddr.toNat (dstAddr.toNat+1036) ∧
      Contains t.external dstAddr 1036 (fun _ => 0) := by
  obtain ⟨a,ha,ga⟩ := at1a0a (beginCursor (h.site consumePin))
  have keep : Keep s a [1] := by
    intro r hr
    rw [ga,setReg,ite_eq_right (by simpa using hr)]
  have init : RejectZero s depth vs 0 a := ⟨h.advance ha (keep 4 (by decide)),keep,
    by rw [ga,BitVec.xor_self]; rfl⟩
  have room := space.move (Binary.Change.still (lo := 0) (hi := 0) ha.mem)
  suffices step : ∀ i, i < 1036 → ∀ b, RejectZero s depth vs i b →
      Binary.Change a b dstAddr.toNat (dstAddr.toNat+i) → WritableRange b dstAddr 1036 →
      ∃ t, StartupByte b t (bump dstAddr i) 0 ∧ RejectZero s depth vs (i+1) t by
    obtain ⟨t,path,post,ch,values⟩ := series (fun _ => 0) _ room init step
    exact ⟨t,ha.route.join path,post.pos,post.keep,(Binary.Change.still ha.mem).then ch,values⟩
  intro i lt b inv _ space'
  have pos := inv.pos
  rw [loopAt,ite_eq_right (Nat.ne_of_lt lt)] at pos
  have eq : gpr b 2 + (gpr b 1 <<< 0) + 0 = bump dstAddr i := by
    rw [inv.keep 2 (by decide),ptr,inv.idx,BitVec.shiftLeft_zero]; exact BitVec.add_zero _
  obtain ⟨c,w⟩ := at1a0c (pos.site consumePin) (by rw [eq]; exact space'.bytes _ lt)
  rw [eq] at w
  have q := pos.afterByte w.toPutByte space' lt (by decide)
    (.inl (by rw [show stackPtr b = stackPtr s from inv.keep 4 (by decide)]
              exact Nat.le_trans (by decide) away))
  obtain ⟨d,hd,gd⟩ := at1a10 (beginCursor (q.site consumePin))
  obtain ⟨e,he,ge,f⟩ := at1a13 hd
  obtain ⟨t,ht,gt⟩ := at1a1a he
  have next : gpr d 1 = BitVec.ofNat 64 (i+1) := by
    rw [gd,w.regs]
    change gpr b 1 + 1 = _
    rw [inv.idx]; exact (BitVec.ofNat_add _ _).symm
  rw [f,next,show (1036 : Word) = BitVec.ofNat 64 1036 by rfl,
    branchAt 0x1a0c 0x1a1c 1036 _ lt (by decide)] at ht
  refine ⟨t,writtenByte (beginCursor (pos.site consumePin)) w ht rfl (by rw [space'.address lt]; exact Nat.le_trans (by decide) (Nat.le_add_right _ _)),⟨q.advance ht (by
    change gpr t 4 = _; rw [gt,ge,gd]; rfl),?_,by rw [gt,ge]; exact next⟩⟩
  intro r hr
  rw [gt,ge,gd,w.regs,setReg,ite_eq_right (by simpa using hr),inv.keep r hr]

end JobChannel.HTTPS.Agent.ServiceElf.Launch.Machine

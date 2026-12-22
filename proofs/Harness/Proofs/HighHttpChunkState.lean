import Harness.Proofs.HighHttpRaw

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighHttp
attribute [local instance] SiteScope.noFill
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http Http.Cpu
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {s t u : Slot.CPU} {n k i j num used len pos : Nat} {env : Origin}
    {bs : List Bytes} {xs ys pre line : Bytes} {c : UInt8} {b : Option UInt8} {ans : Option Bytes}

theorem lineTop {line : Bytes} {m : Nat} (a : ChunkTop s num pre xs k) (q : FrameAt s i)
    (r : LineRead env s t j xs k (some line) ys m bs) :
    ChunkTop t num pre ys m := by
  have bp := r.kept 5 (by decide)
  have ch := r.delta.change
  have d := r.data line rfl
  exact ⟨⟨(q.slot ch (Nat.le_refl _) bp 88).2.trans a.out,
    (q.slot ch (Nat.le_refl _) bp 64).1.trans a.zero,by rw [dword,r.kept 12 (by decide)]; exact a.index,
    r.delta.resident a.data (by decide) (rawBound a.bound),a.bound,d.ahead,d.count,d.limit⟩,
    by rw [dword,r.kept 3 (by decide)]; exact a.total⟩

theorem readBase (a : ChunkBase s num pre xs k)
    (r : ByteRead env s t j xs bs (some c) ys) : ChunkBase t num pre ys k :=
  ⟨r.slots.out.trans a.out,r.slots.size.trans a.zero,by rw [dword,r.kept 12 (by decide)]; exact a.index,
    r.raw a.data a.bound,a.bound,r.ahead c rfl,r.slots.count.trans a.count,a.limit⟩

theorem readPart (a : ChunkPart s num used len pre xs k)
    (r : ByteRead env s t j xs bs (some c) ys) : ChunkPart t num used len pre ys k :=
  ⟨readBase a.toChunkBase r,by rw [r.slots.used]; exact a.prev,
    by rw [r.kept 13 (by decide)]; exact a.size,a.room⟩

theorem writePart (a : ChunkPart s num used len pre xs k)
    (r : RawByteCert s t j pre c) (room : pre.length < bodyMax) :
    ChunkPart t num used len (pre ++ [c]) xs k :=
  ⟨⟨r.slots.out.trans a.out,r.slots.size.trans a.zero,by rw [dword,r.regs]; exact a.index,
    r.bytes,by rw [List.length_append,List.length_singleton]; exact room,
    r.ahead a.ahead,r.slots.count.trans a.count,a.limit⟩,by rw [r.slots.used]; exact a.prev,
    by rw [r.regs]; exact a.size,a.room⟩

theorem chunksBeginCert (q : FrameAt s 0x209f) (a : BodyStart s .chunked xs k) :
    ∃ t, LocalPath s t 0x20aa 40 ∧ ChunkTop t 0 [] xs k := by
  have p := q.point.here
  obtain ⟨b,pb,gb⟩ := (ProtectedPath.start p).edit (op := op209f p.wide) 0x20a1 0
    ((dword s 0 ^^^ dword s 0).setWidth 64) (pinned209f p.wide) p.ip rfl rfl
  rw [BitVec.xor_self] at gb
  have start : LocalPath s b 0x20a1 0 := .path q pb
    (by change gpr b 4 = _; rw [gb]; rfl) (by rw [gb]; rfl)
  obtain ⟨d,w⟩ := writeCell start.here (op := op20a1 p.wide) 0x20a5 64 (gpr b 0)
    (pinned20a1 p.wide) ⟨pb.ip,start.here.write 64 8⟩ rfl rfl
  have init := (start.widen 40).then w.run
  have h := init.here.point.here
  obtain ⟨e,pe,ge⟩ := (ProtectedPath.start h).edit (op := op20a5 p.wide) 0x20a8 12
    ((dword d 12 ^^^ dword d 12).setWidth 64) (pinned20a5 p.wide) h.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pe.edit (op := op20a8 p.wide) 0x20aa 3
    ((dword e 3 ^^^ dword e 3).setWidth 64) (pinned20a8 p.wide) pe.ip rfl rfl
  rw [BitVec.xor_self] at ge gt
  have last : LocalPath d t 0x20aa 0 := .path init.here pt
    (by change gpr t 4 = _; rw [gt,ge]; rfl) (by rw [gt,ge]; rfl)
  have run := init.then (last.widen 40)
  have out : slot64 d 88 = slot64 b 88 := w.put.other start.here 88 64
  have clear : slot64 d 64 = gpr b 0 := w.put.value
  exact ⟨t,run,⟨(last.body init.here).out.trans (out.trans ((start.body q).out.trans a.output)),
    by rw [(last.body init.here).size,lowSlot,clear,gb]; rfl,
    by rw [dword,gt,ge]; rfl,by intro j lt; simp at lt,by decide,run.ahead a.ahead,
    run.count.trans a.counter,a.bound⟩,by rw [dword,gt]; rfl⟩

theorem advanceChunkCert (q : FrameAt s 0x2148) (a : ChunkPart s num used len pre xs k)
    (total : pre.length = used+len) (bound : num < 8192) :
    ∃ t, LocalPath s t (if num+1 = 8192 then 0x215f else 0x20aa) 0 ∧
      ChunkTop t (num+1) pre xs k := by
  have p := q.point.here
  obtain ⟨b,pb,gb⟩ := (ProtectedPath.start p).edit (op := op2148 p.wide) 0x214c 13
    ((dword s 13 + slot32 s 68).setWidth 64) (pinned2148 p.wide) ⟨p.ip,q.read 68 4⟩ rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.edit (op := op214c p.wide) 0x214f 12 ((dword b 12 + 1).setWidth 64)
    (pinned214c p.wide) pb.ip rfl rfl
  obtain ⟨d,pd,gd⟩ := pc.edit (op := op214f p.wide) 0x2152 3 ((dword c 13).setWidth 64)
    (pinned214f p.wide) pc.ip rfl rfl
  obtain ⟨e,pe,ge,ef⟩ := pd.plain (op := op2152 p.wide) 0x2159
    (pinned2152 p.wide) pd.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pe.branch (op := op2159 p.wide) 0x20aa 0x215f 5
    (pinned2159 p.wide) pe.ip rfl rfl
  have old : (dword b 12).toNat = num := by rw [dword,gb]; exact a.index
  have inc : dword d 12 = dword b 12 + 1 := by rw [dword,gd,gc]; exact Http.Cpu.low32 _
  have idx : (dword d 12).toNat = num+1 := by
    rw [inc,BitVec.toNat_add_of_lt,old]
    · rfl
    · rw [old]; change num+1 < 2^32; omega
  have f : CoreTransfer.status e = cmpSpec (dword d 12) 8192 := sameFlags ef.flags
  have eq : (dword d 12 == 8192) = decide (num+1 = 8192) := by
    rw [Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq,← BitVec.toNat_inj,idx]; rfl
  rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF,eq] at pt
  have site : (if !decide (num+1 = 8192) then 0x20aa else 0x215f : Nat) =
      (if num+1 = 8192 then 0x215f else 0x20aa) := by simp
  rw [site] at pt
  have run : LocalPath s t _ 0 := .path q pt
    (by change gpr t 4 = _; rw [gt,ge,gd,gc,gb]; rfl) (by rw [gt,ge,gd,gc,gb]; rfl)
  have room := Nat.lt_of_le_of_lt a.room (by decide : bodyMax < 2^32)
  have cap : (dword s 13).toNat = len := by
    rw [dword,BitVec.toNat_setWidth,a.size,Nat.mod_eq_of_lt (by omega)]
  have curr : dword c 13 = dword s 13 + slot32 s 68 := by rw [dword,gc,gb]; exact Http.Cpu.low32 _
  have add : dword t 3 = dword c 13 := by rw [dword,gt,ge,gd]; exact Http.Cpu.low32 _
  exact ⟨t,run,⟨(run.body q).out.trans a.out,(run.body q).size.trans a.zero,
    by rw [dword,gt,ge]; exact idx,run.raw a.data a.bound,a.bound,run.ahead a.ahead,
    run.count.trans a.count,a.limit⟩,by
      rw [add,curr,BitVec.toNat_add_of_lt (by rw [cap,a.prev]; omega),cap,a.prev,total,Nat.add_comm]⟩

theorem saveCountCert (q : FrameAt s 0x21d1) :
    ∃ t, LocalPath s t 0x21d5 40 ∧ slot32 t 64 = dword s 0 := by
  have p := q.point.here
  obtain ⟨t,put⟩ := writeCell q (op := op21d1 p.wide) 0x21d5 64 (gpr s 0)
    (pinned21d1 p.wide) ⟨p.ip,q.write 64 8⟩ rfl rfl
  have val : slot64 t 64 = gpr s 0 := put.put.value
  exact ⟨t,put.run,by rw [lowSlot,val]; rfl⟩

theorem tooManyCert {pos : Nat} {written : Bytes}
    (run : Fragment env s t 0x215f bs pos written) :
    ∃ u, Resolution env s u bs [] pos written := by
  have p := run.here.point.here
  obtain ⟨b,pb,gb,_⟩ := (ProtectedPath.start p).plain (op := op215f p.wide) 0x21b5
    (pinned215f p.wide) p.ip rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.edit (op := op21b5 p.wide) 0x21b7 0
    ((dword b 0 ^^^ dword b 0).setWidth 64) (pinned21b5 p.wide) pb.ip rfl rfl
  obtain ⟨d,pd,gd,_⟩ := pc.plain (op := op21b7 p.wide) 0x21d1
    (pinned21b7 p.wide) pc.ip rfl rfl
  rw [BitVec.xor_self] at gc
  have start := run.later pd (by change gpr d 4 = _; rw [gd,gc,gb]; rfl) (by rw [gd,gc,gb]; rfl)
  obtain ⟨e,w,val⟩ := saveCountCert start.here
  exact (start.after w.step).zeroBody (by rw [val,dword,gd,gc]; rfl)

theorem cleanAppend {ds : List Bytes} (first : [] ∉ bs) (later : [] ∉ ds) : [] ∉ bs ++ ds :=
  fun bad => (List.mem_append.mp bad).elim first later

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighHttp

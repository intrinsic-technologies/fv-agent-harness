import Harness.Proofs.HighHttpParts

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

variable {s t u : Slot.CPU} {n k i j pos : Nat} {env : Origin} {bs : List Bytes}
    {xs ys pre raw written : Bytes} {c : UInt8} {b : Option UInt8}

theorem checkTrailingCert (q : FrameAt s 0x21d5) :
    ∃ t, ProtectedPath s t 0x2164 ∧ stackPtr t = stackPtr s ∧ gpr t 5 = gpr s 5 ∧
      dword t 13 = if Http.Cpu.current s = blockEnd s then slot32 s 64 else 0 := by
  have p := q.point.here
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start p).edit (op := op21d5 p.wide) 0x21db 0
    ((Http.Cpu.current s).setWidth 64)
    (pinned21d5 p.wide) ⟨p.ip,q.space.block.readAt⟩ rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := op21db p.wide) 0x21de 13
    ((dword a 13 ^^^ dword a 13).setWidth 64) (pinned21db p.wide) pa.ip rfl rfl
  rw [BitVec.xor_self] at gb
  obtain ⟨c,pc,gc,e⟩ := pb.plain (op := op21de p.wide) 0x21e4
    (pinned21de p.wide) ⟨pb.ip,q.space.block.readEnd.of_external_eq pb.mem⟩ rfl rfl
  have r : LocalPath s c 0x21e4 0 := .path q pc
    (by change gpr c 4 = _; rw [gc,gb,ga]; rfl) (by rw [gc,gb,ga]; rfl)
  obtain ⟨d,pd,gd⟩ := pc.edit (op := op21e4 p.wide) 0x21e9 13
    ((if cond c 4 then slot32 c 64 else dword c 13).setWidth 64)
    (pinned21e4 p.wide) ⟨pc.ip,r.here.read 64 4⟩ rfl rfl
  obtain ⟨t,pt,gt,_⟩ := pd.plain (op := op21e9 p.wide) 0x2164
    (pinned21e9 p.wide) pd.ip rfl rfl
  have f : CoreTransfer.status c = cmpSpec (dword b 0) (blockEnd b) := sameFlags e.flags
  have eax : dword b 0 = Http.Cpu.current s := by rw [dword,gb,ga]; exact Http.Cpu.low32 _
  have end_ : blockEnd b = blockEnd s := by rw [blockEnd,pb.mem]; rfl
  have clear : dword c 13 = 0 := by rw [dword,gc,gb]; rfl
  refine ⟨t,pt,by change gpr t 4 = _; rw [gt,gd]; exact r.sp,by rw [gt,gd]; exact r.bp,?_⟩
  rw [dword,gt,gd,CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF,eax,end_,clear,(r.slot q 64).1]
  simp only [beq_iff_eq]
  exact Http.Cpu.low32 _

theorem Fragment.trailing (r : Fragment env s t 0x21d5 bs pos written) (ahead : ReadAhead t xs)
    (length : slot32 t 64 = BitVec.ofNat 32 raw.length) (bytes : Resident t.external rawPtr raw) :
    ∃ u, Resolution env s u bs (if xs = [] then raw else []) pos written := by
  obtain ⟨u,p,sp,bp,val⟩ := checkTrailingCert r.here
  simp only [ahead.endTest,length] at val
  refine ⟨u,r.later p sp bp,?_,?_⟩
  · split
    · rw [p.mem]; exact bytes
    · intro k lt; simp at lt
  · split <;> rename_i eq <;> simpa [eq] using val

theorem Fragment.zeroBody (r : Fragment env s t 0x21d5 bs pos written) (zero : slot32 t 64 = 0) :
    ∃ u, Resolution env s u bs [] pos written := by
  obtain ⟨u,p,sp,bp,val⟩ := checkTrailingCert r.here
  exact ⟨u,r.later p sp bp,by intro k lt; simp at lt,by simpa [zero] using val⟩

structure RawByteCert (s t : Slot.CPU) (j : Nat) (pre : Bytes) (c : UInt8) : Prop where
  run : ∀ {env : Origin}, Fragment env s t j [] pre.length [c]
  slots : BodySlots s t
  regs : gpr t = gpr s
  ahead : ∀ {xs : Bytes}, ReadAhead s xs → ReadAhead t xs
  bytes : Resident t.external rawPtr (pre ++ [c])

theorem rawByteCert (q : FrameAt s i) (site : At t j) (cert : CertStep s t)
    (st : PutBlock s t j (bump rawPtr pre.length) c.toBitVec)
    (old : Resident s.external rawPtr pre) (room : pre.length < bodyMax)
    (away : ProtectedOffset j := by decide) :
    RawByteCert s t j pre c := by
  have addr := q.out.address room
  have ch : Binary.Change s t (bump rawPtr pre.length).toNat
      ((bump rawPtr pre.length).toNat+1) := st.change
  have lo : rawPtr.toNat ≤ (bump rawPtr pre.length).toNat := by omega
  have hi : (bump rawPtr pre.length).toNat+1 ≤ 0x1013e7db0 :=
    Nat.le_trans (by rw [addr,Nat.add_assoc]; exact Nat.add_le_add_left room _)
      (by decide : rawPtr.toNat + bodyMax ≤ _)
  have top := Nat.le_trans hi (Nat.le_trans (by decide) q.point.top)
  have d := InputDelta.localStore ch (Nat.le_trans (by decide) lo) hi top (Nat.le_trans hi (by decide))
  have bp := congrFun st.regs 5
  have sp : stackPtr t = stackPtr s := congrFun st.regs 4
  have sm := Nat.le_of_lt (bump rawPtr pre.length).isLt
  have keep : ProtectedWrite s t :=
    ⟨Code.preserve ch (.inr (Nat.le_trans (by decide) lo)) (.inl (Nat.le_trans hi (by decide))),
      .above ch (Nat.le_trans (by decide) lo)⟩
  have target : ProtectedTarget t := by
    unfold ProtectedTarget
    rw [site.ip]
    exact ⟨away.1,away.2.1,fun eq => (away.2.2 eq).elim⟩
  refine ⟨⟨Progress.walk (.fixed (ProtectedWalk.one cert keep target)) (.above ch (Nat.le_trans (by decide) lo)),q.next site d.change (Nat.le_refl _) sp bp,sp,
    ⟨d.change.expand (Nat.le_refl _) (by omega),d.fixed,fun x _ h =>
      ch.other x (.inl (Nat.lt_of_lt_of_le h lo)),d.flags⟩,
    ⟨fun _ => room,(putByteExtends st old addr).tail,?_⟩⟩,
    ⟨(q.slot ch top bp 88).2,(q.slot ch top bp 64).1,(q.slot ch top bp 68).1,?_⟩,
    st.regs,fun r => keepAhead r ch (Nat.le_trans (by decide) lo) sm,
    putByteExtends st old addr⟩
  · intro i lt off
    apply ch.other
    rw [rawAddress lt,addr]
    rw [List.length_singleton] at off
    omega
  · rw [metaCount,loadBefore ch _ _ (Nat.le_trans (by decide) lo) sm]; rfl

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighHttp

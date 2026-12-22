import Harness.Proofs.ProcessTransportBufferGuestPaths

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2600000
set_option maxRecDepth 16384

namespace JobChannel.HTTPS.Agent.ServiceElf.Buffer.Certified
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu ServiceElf.Transport
open Launch.Machine (pushFrameStep textEnd srcEnd)
open ToolsArgs (CStringAt)

attribute [local instance] SiteScope.noFill

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    {s t u root origin : X86.State σ} {i j n : Nat} {ra v d base used cap src : Word}
    {xs : Bytes} {vs : List Word}

private theorem x1cb [DataModel σ] (h : LocalCursor copyCode origin s 0x1cb) (rd : DataReadable s (gpr s 6 + (gpr s 1 <<< 0) + 0) 1) :
    ∃ t, LocalCursor copyCode origin t 0x1cf ∧
      gpr t = setReg (gpr s) 8 (mergeGPR 8 (memLoad s.external (gpr s 6 + (gpr s 1 <<< 0) + 0) 8) (gpr s 8)) := by
  obtain ⟨t,go,e⟩ := localExec h 0x1cf
    (mov_r8_m8_rex_effect_step_data 0x1000001cb 0x44 (by decide) 0 (.sib 6 (some 1) 0 .none) (by decide) (by decide) (by decide))
    (mov_r8_m8_rex_effect_exact_data 0x1000001cb 0x44 (by decide) 0 (.sib 6 (some 1) 0 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 8) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl

private theorem x1cf [DataModel σ] (h : Binary.Site copyCode s 0x1cf)
    (w : DataWritable s (gpr s 0 + (gpr s 1 <<< 0) + 0) 1) :
    ∃ t, PutByte s t 0x1d3 (gpr s 0 + (gpr s 1 <<< 0) + 0) (octet s 8) ∧ CertStep s t := by
  obtain ⟨t,v⟩ := Binary.put h 0x1d3 w (octet s 8)
    (mov_m8_r8_rex_effect_step_data 0x1000001cf 0x44 (by decide) 0 (.sib 0 (some 1) 0 .none) (by decide) (by decide) (by decide))
    (mov_m8_r8_rex_effect_exact_data 0x1000001cf 0x44 (by decide) 0 (.sib 0 (some 1) 0 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM8R8Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM8R8Effect]) rfl)
  have edge := certRecord h
    (mov_m8_r8_rex_effect_step_data 0x1000001cf 0x44 (by decide) 0 (.sib 0 (some 1) 0 .none) (by decide) (by decide) (by decide))
    (mov_m8_r8_rex_effect_exact_data 0x1000001cf 0x44 (by decide) 0 (.sib 0 (some 1) 0 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl v.next (by rw [v.rip]; decide)
  exact ⟨t,v,edge⟩

private theorem x1d3 (h : LocalCursor copyCode origin s 0x1d3) :
    ∃ t, LocalCursor copyCode origin t 0x1d6 ∧
      gpr t = setReg (gpr s) 1 (gpr s 1 + 1) := by
  obtain ⟨t,go,e⟩ := localExec h 0x1d6
    (inc_r64_effect_step 0x1000001d3 0x48 0xc1 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x1000001d3 0x48 0xc1 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

private theorem x1d6 (h : LocalCursor copyCode origin s 0x1d6) :
    ∃ t, LocalCursor copyCode origin t 0x1d9 ∧
      gpr t = gpr s ∧
      cond t 5 = !(gpr s 2 == gpr s 1) := by
  obtain ⟨t,go,e⟩ := localExec h 0x1d9
    (cmp_r64_r64_effect_step 0x1000001d6 0x48 0xca (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x1000001d6 0x48 0xca (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 2) (gpr s 1) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

private theorem x1d9 [DataModel σ] (h : LocalCursor copyCode origin s 0x1d9) :
    ∃ t, LocalCursor copyCode origin t (if cond s 5 then 0x1cb else 0x1db) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := localExec h (if cond s 5 then 0x1cb else 0x1db)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000001d9) (jcc_rel8_effect_step 0x1000001d9 5 0xf0) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000001d9) (jcc_rel8_effect_exact 0x1000001d9 5 0xf0) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x1cb else pcAt 0x1db) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

variable [DataModel σ] [Separate σ] {k : Nat}

structure Loop (root : X86.State σ) (vs : List Word) (n k : Nat) (s : X86.State σ) : Prop where
  pos : Saved s (loopPC k n) 0 vs
  keep : Keep root s [1,8]
  index : gpr s 1 = BitVec.ofNat 64 k
  cert : CertWalk root s
  safe : srcEnd ≤ (gpr root 0).toNat → ProtectedWalk root s

theorem next (h : Loop root vs xs.length k s) (lt : k < xs.length)
    (source : Binary.ByteSource s (gpr root 6) xs)
    (w : WritableRange s (gpr root 0) xs.length)
    (len : (gpr root 2).toNat = xs.length)
    (above : (stackPtr root).toNat + 8*vs.length ≤ (gpr root 0).toNat) :
    ∃ t, ByteStep copyCode s t (bump (gpr root 0) k) xs[k] ∧ Loop root vs xs.length (k+1) t := by
  have p := h.pos
  rw [loopPC,ite_eq_right (Nat.ne_of_lt lt)] at p
  have src : gpr s 6 + (gpr s 1 <<< 0) + 0 = bump (gpr root 6) k := by
    rw [h.keep 6 (by decide),h.index,BitVec.shiftLeft_zero]; exact BitVec.add_zero _
  obtain ⟨a,pa,ga⟩ := x1cb (LocalCursor.start (p.site copyPin)) (by rw [src]; exact source.read k lt)
  have val : octet a 8 = xs[k].toBitVec := by
    rw [octet,ga,src,resident8 source.data k lt]; exact narrow _ _
  have addr : gpr a 0 + (gpr a 1 <<< 0) + 0 = bump (gpr root 0) k := by
    rw [ga]
    change gpr s 0 + (gpr s 1 <<< 0) + 0 = _
    rw [h.keep 0 (by decide),h.index,BitVec.shiftLeft_zero]; exact BitVec.add_zero _
  have wa := w.move (Binary.Change.still (lo := 0) (hi := 0) pa.mem)
  obtain ⟨b,wb,edge⟩ := x1cf pa.toSite (by rw [addr]; exact wa.bytes k lt)
  rw [addr] at wb
  have sp : stackPtr a = stackPtr s := by change gpr a 4 = _; rw [ga]; rfl
  have same : stackPtr a = stackPtr root := sp.trans (h.keep 4 (by decide))
  have low : 0x100300000 ≤ (stackPtr s).toNat := p.bank.free.low
  have cut : textEnd ≤ (gpr root 0).toNat := by
    change 0x100026d6b ≤ _
    rw [← same,sp] at above
    omega
  have pb := (p.readOnly pa.toCursor sp).afterByte wb wa lt cut (.inr (by rw [same]; exact above))
  obtain ⟨c,pc,gc⟩ := x1d3 (LocalCursor.start (pb.site copyPin))
  obtain ⟨e,pe,ge,fe⟩ := x1d6 pc
  obtain ⟨t,pt,gt⟩ := x1d9 pe
  have count : gpr c 2 = BitVec.ofNat 64 xs.length := by
    rw [gc,wb.regs,ga,← len,BitVec.ofNat_toNat]; exact h.keep 2 (by decide)
  have index : gpr c 1 = BitVec.ofNat 64 k + 1 := by
    rw [gc,wb.regs,ga]; exact congrArg (· + (1 : Word)) h.index
  have small : xs.length < 2^64 := by rw [← len]; exact (gpr root 2).isLt
  rw [fe,count,index,certCopyBranch lt small] at pt
  refine ⟨t,wb.between pa.toCursor pt.toCursor (by rw [val]) (by decide),
    pb.readOnly pt.toCursor (by change gpr t 4 = _; rw [gt,ge,gc]; rfl),?_,?_,
    h.cert.join (pa.safe.walk.join (.cons edge pt.safe.walk)),?_⟩
  · intro j hj
    have ne := hj
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ne
    rw [gt,ge,gc,wb.regs,ga]
    simp only [setReg,ne.1,ne.2,ite_false]
    exact h.keep j hj
  · rw [gt,ge,index,BitVec.ofNat_add]; rfl
  · intro high
    have wr := ProtectedWrite.stack wb.change (by rw [wa.address lt]; omega)
    exact (h.safe high).join (pa.safe.join ((arrive edge wr wb.rip).join pt.safe))

theorem copy (p : Saved s 0x1cb 0 vs) (z : gpr s 1 = 0)
    (source : Binary.ByteSource s (gpr s 6) xs)
    (w : WritableRange s (gpr s 0) xs.length)
    (len : (gpr s 2).toNat = xs.length) (pos : 0 < xs.length)
    (above : (stackPtr s).toNat + 8*vs.length ≤ (gpr s 0).toNat)
    (apart : (gpr s 6).toNat + xs.length ≤ (gpr s 0).toNat) :
    ∃ t, CertWalk s t ∧ (srcEnd ≤ (gpr s 0).toNat → ProtectedWalk s t) ∧ Saved t 0x1db 0 vs ∧ Keep s t [1,8] ∧
      Binary.Change s t (gpr s 0).toNat ((gpr s 0).toNat + xs.length) ∧
      Resident t.external (gpr s 0) xs := by
  have init : Loop s vs xs.length 0 s :=
    ⟨by rw [loopPC,ite_eq_right (Nat.ne_of_lt pos)]; exact p,fun _ _ => rfl,z,.nil _,fun _ => .nil _⟩
  obtain ⟨t,_,last,ch,mem⟩ := fillBytes copyCode xs (Loop s vs xs.length) w init (by
    intro i lt a state delta
    exact next state lt (source.move delta apart (Nat.le_of_lt (gpr s 0).isLt))
      (w.move delta) len above)
  have done := last.pos
  rw [loopPC,ite_eq_left rfl] at done
  exact ⟨t,last.cert,last.safe,done,last.keep,ch,mem⟩

end JobChannel.HTTPS.Agent.ServiceElf.Buffer.Certified

import Harness.Proofs.HighAdmitProtectedLib

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open ToolsArgs (Returned LibLayout LibMemory libSpill CStringAt WriteLayout CopyInput
  writePrefix CompareResult octetEq countNonzero readFirst)
open JobChannel.Controller.UTF8
open JobChannel.Controller (word32 natWord32 octet_wide)
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u origin : X86.State σ}

open ServiceElf.Ulib
open History.Machine (Space Writable PrivateCursor PrivatePC privateExec)

private theorem xc9 (h : PrivateCursor strlenCode origin s 0xc9) :
    ∃ t, PrivateCursor strlenCode origin t 0xcc ∧
      gpr t = setReg (gpr s) 5 (gpr s 4) := by
  obtain ⟨t,go,e⟩ := privateExec h 0xcc
    (mov_r64_r64_effect_step 0x1000000c9 0x48 0xe5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000000c9 0x48 0xe5 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 5) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 5,.rip]; simp; exact ne) rfl

private theorem xcc (h : PrivateCursor strlenCode origin s 0xcc) :
    ∃ t, PrivateCursor strlenCode origin t 0xd3 ∧
      gpr t = setReg (gpr s) 0 (-1#64) := by
  obtain ⟨t,go,e⟩ := privateExec h 0xd3
    (mov_r64_imm32_effect_step 0x1000000cc 0x48 0xc0 (by decide) (by decide) (by decide) 0xffffffff)
    (mov_r64_imm32_effect_exact 0x1000000cc 0x48 0xc0 (by decide) (by decide) (by decide) 0xffffffff)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

private theorem xd3 [DataModel σ] (h : PrivateCursor strlenCode origin s 0xd3) (rd : DataReadable s (gpr s 7 + (gpr s 0 <<< 0) + 1) 1) :
    ∃ t, PrivateCursor strlenCode origin t 0xd8 ∧
      gpr t = gpr s ∧
      cond t 5 = !(memLoad s.external (gpr s 7 + (gpr s 0 <<< 0) + 1) 8 == 0) := by
  obtain ⟨t,go,e⟩ := privateExec h 0xd8
    (cmp_m8_imm8_effect_step_data 0x1000000d3 (.sib 7 (some 0) 0 (.d8 0x1)) (by decide) (by decide) (by decide) 0x0)
    (cmp_m8_imm8_effect_exact_data 0x1000000d3 (.sib 7 (some 0) 0 (.d8 0x1)) (by decide) (by decide) (by decide) 0x0)
    ⟨h.rip,rd⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (memLoad s.external (gpr s 7 + (gpr s 0 <<< 0) + 1) 8) 0 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

private theorem xd8 (h : PrivateCursor strlenCode origin s 0xd8) :
    ∃ t, PrivateCursor strlenCode origin t 0xdc ∧
      gpr t = setReg (gpr s) 0 (gpr s 0 + 1) ∧
      cond t 5 = cond s 5 := by
  obtain ⟨t,go,e⟩ := privateExec h 0xdc
    (lea_r64_effect_step 0x1000000d8 0x48 (by decide) 0 (.base 0 (.d8 0x1)) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000000d8 0x48 (by decide) 0 (.base 0 (.d8 0x1)) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · refine written (t := t) (s := s) (d := 0) e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl
  · have f : CoreTransfer.status t = CoreTransfer.status s :=
      e.agrees.agree .flags (by change _ ∉ [Component.reg 0,.rip]; decide) rfl
    rw [CoreTransfer.cond,CoreTransfer.cond,f]

private theorem xdc [DataModel σ] (h : PrivateCursor strlenCode origin s 0xdc) :
    ∃ t, PrivateCursor strlenCode origin t (if cond s 5 then 0xd3 else 0xde) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := privateExec h (if cond s 5 then 0xd3 else 0xde)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000000dc) (jcc_rel8_effect_step 0x1000000dc 5 0xf5) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000000dc) (jcc_rel8_effect_exact 0x1000000dc 5 0xf5) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0xd3 else pcAt 0xde) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

variable [DataModel σ] [StackModel σ] {k : Nat} {xs ys : Bytes}

omit [StackModel σ] in
theorem protectedStrlenLoop (h : ProtectedLibAt strlenCode s t 0xd3 (libSpill s))
    (src : CStringAt t (bump (gpr t 7) k) xs) (idx : gpr t 0 + 1 = BitVec.ofNat 64 k) :
    ∃ u, ProtectedLibAt strlenCode s u 0xde (libSpill s) ∧ gpr u 0 = BitVec.ofNat 64 (k+xs.length) := by
  induction xs generalizing k t
  all_goals
    have addr : gpr t 7 + (gpr t 0 <<< 0) + 1 = bump (gpr t 7) k + 0 := by
      rw [BitVec.shiftLeft_zero,BitVec.add_assoc,idx,bump]; exact (BitVec.add_zero _).symm
    obtain ⟨a,pa,ga,fa⟩ := xd3 (PrivateCursor.start h.toSite) (by rw [addr]; exact (cByte src).1)
    obtain ⟨b,pb,gb,fb⟩ := xd8 pa
    obtain ⟨d,pd,gd⟩ := xdc pb
    have hd := h.scratch pd (by intro r ne _ _ _ _; rw [gd,gb,ga,setReg,ite_eq_right ne])
    have count : gpr d 0 = BitVec.ofNat 64 k := by rw [gd,gb,ga,idx]; rfl
    rw [fb,fa,addr,(cByte src).2,byteEq] at hd
    first
    | exact ⟨d,hd,count⟩
    | rename_i b' ys ih
      have nz : b' ≠ 0 := fun e => src.clean (List.mem_cons.mpr (.inl e.symm))
      rw [List.headD_cons,decide_eq_false nz] at hd
      have next : CStringAt d (bump (gpr d 7) (k+1)) ys := by
        rw [gd,gb,ga,bump_add]
        exact cNext src pd.mem
      obtain ⟨u,hu,v⟩ := ih hd next (by rw [count,BitVec.ofNat_add]; rfl)
      rw [List.length_cons,show k + (ys.length + 1) = k+1+ys.length by omega]
      exact ⟨u,hu,v⟩

theorem protectedStrlenRetAbove [Separate σ] (above : Launch.Machine.srcEnd ≤ (pushAddr s).toNat)
    (away : PrivatePC (stackTop s))
    (h : Binary.Site strlenCode s 0xc8) (l : LibLayout strlenCode s)
    (src : ∀ t : X86.State σ, t.external = libSpill s → CStringAt t (gpr s 7) xs)
    (safe : SafeReturn (stackTop s)) :
    ∃ u, Returned strlenCode s u (libSpill s) (BitVec.ofNat 64 xs.length) ∧ ProtectedWalk s u := by
  obtain ⟨a,ha,keep⟩ := protectedLibEnterAbove above h l 0xc9 0xcc (fun p => xc9 p) rfl rfl rfl
  obtain ⟨b,pb,gb⟩ := xcc (PrivateCursor.start ha.toSite)
  have hd := ha.scratch pb (by intro r n _ _ _ _; rw [gb,setReg,ite_eq_right n])
  have ptr : gpr b 7 = gpr s 7 := by rw [gb]; exact keep 7 (by decide) (by decide)
  obtain ⟨e,he,val⟩ := protectedStrlenLoop (k := 0) (xs := xs) hd
    (by rw [bump_zero,ptr]; exact src b hd.mem) (by rw [gb]; change -1#64 + 1 = 0#64; decide)
  obtain ⟨u,hu⟩ := protectedLibLeave away safe he l.toLibMemory 0xdf rfl rfl rfl rfl rfl
  rw [val,Nat.zero_add] at hu
  exact ⟨u,hu⟩

theorem protectedStrlenRet [Separate σ] (room : Space s 8) (away : PrivatePC (stackTop s))
    (h : Binary.Site strlenCode s 0xc8) (l : LibLayout strlenCode s)
    (src : ∀ t : X86.State σ, t.external = libSpill s → CStringAt t (gpr s 7) xs)
    (safe : SafeReturn (stackTop s)) :
    ∃ u, Returned strlenCode s u (libSpill s) (BitVec.ofNat 64 xs.length) ∧ ProtectedWalk s u := by
  refine protectedStrlenRetAbove ?_ away h l src safe
  rw [room.push (by decide)]
  change 0x103ef1000 ≤ _
  unfold Space at room
  omega

end JobChannel.HTTPS.Agent.ServiceElf.Transport

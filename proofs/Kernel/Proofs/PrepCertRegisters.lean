import Kernel.Proofs.PrepCertBase

namespace Kernel.Proofs.Direct.PrepCert
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

theorem advancePC {s : X86.State Ram} (q : IRQ.Quiet s) (next : Addr) :
    (if !false && !s.Repeat_String_Operation && !s.«MSRLIST::In_Process» then next else s.RIP)
      = next := by rw [q.repeatClear,q.msr]; rfl

theorem effective (s : X86.State Ram) (am : AddrMode) (k : Nat) :
    am.addrAt s k = (project s).ea am k := by
  cases am with
  | base b d => simp [AddrMode.addrAt,AddrMode.addr,AddrMode.reg64,View.ea,View.reg,project]
  | rip d => rfl
  | sib b i sc d => cases i <;> simp [AddrMode.addrAt,AddrMode.addr,AddrMode.reg64,View.ea,View.reg,project]
  | abs i sc d => cases i <;> simp [AddrMode.addrAt,AddrMode.addr,AddrMode.reg64,View.ea,View.reg,project]

namespace Form
open Direct.Form (assign alu flagOp move imm32 xor32 add8 compare8 jcc nop move32 imm64 signed32 lea cmov64
  test64 shr64 orImm8 orImm32 add64 addImm32 cmpImm32 cmp32 inc64 inc32 or64 shl64 cmp64 nop1 nop2)
variable {n : Nat}

private theorem fullWidth (hn : n = 64 ∨ n = 32) (v : BitVec n) (old : Addr) :
    mergeGPR n v old = v.setWidth 64 := by
  rcases hn with rfl | rfl
  · rw [mergeGPR_64]; simp
  · rfl

theorem assign_ok {bs : List UInt8} {r : BitVec 5} {f : View → BitVec n}
    (hn : n = 64 ∨ n = 32)
    (step : ∀ [Bindings] [mm : MemoryModel Ram] (s : X86.State Ram), IRQ.Armed s → BytesAt s s.RIP bs →
      s.RIP.toNat + bs.length ≤ mm.limit →
      X86.Machine.step s = some (.next (afterStep s bs.length fun t =>
        writeResult t (.reg r) (f (project s)) (BitVec.add s.RIP (BitVec.ofNat 64 bs.length))))) :
    Verified (assign bs r f) := by
  intro _ _ _ _ _ s h _ hc _
  refine ⟨trivial,_,step s h.armed (h.encodedAt hc) (h.low hc),rfl,rfl,advancePC h.armed.ready _,
    ?_,rfl,rfl,.same⟩
  change Vector.set s.GPR (gprIndex r) (mergeGPR n (f (project s)) s.GPR[gprIndex r]) = _
  rw [fullWidth hn]; rfl

theorem alu_ok {bs : List UInt8} {r : BitVec 5} {bits : Nat}
    {f : View → Runtime.Oracle → BitVec n × StatusFlags}
    (hn : n = 64 ∨ n = 32)
    (step : ∀ [Bindings] [mm : MemoryModel Ram] (s : X86.State Ram), IRQ.Armed s → BytesAt s s.RIP bs →
      s.RIP.toNat + bs.length ≤ mm.limit →
      X86.Machine.step s = some (.next (afterStep s bs.length fun t =>
        writeOutputs t (.reg r) (f (project t) t.oracle) bits
          (BitVec.add s.RIP (BitVec.ofNat 64 bs.length))))) :
    Verified (alu bs r bits f) := by
  intro _ _ _ _ _ s h _ hc _
  refine ⟨trivial,_,step s h.armed (h.encodedAt hc) (h.low hc),rfl,
    fixedPart_afterStep_writeOutputs s bs.length r (fun t => f (project t) t.oracle) bits _,
    advancePC h.armed.ready _,?_,rfl,rfl,.same⟩
  let q := oracleSkip s.oracle (464 * (bs.length + 1))
  change Vector.set s.GPR (gprIndex r) (mergeGPR n (f (project s) q).1 s.GPR[gprIndex r]) = _
  rw [fullWidth hn]; rfl

theorem flagOp_ok {bs : List UInt8} {bits : Nat} {f : View → Runtime.Oracle → StatusFlags}
    (step : ∀ [Bindings] [mm : MemoryModel Ram] (s : X86.State Ram), IRQ.Armed s → BytesAt s s.RIP bs →
      s.RIP.toNat + bs.length ≤ mm.limit →
      X86.Machine.step s = some (.next (afterStep s bs.length fun t =>
        writeFlagsOutputs t (f (project t) t.oracle) bits
          (BitVec.add s.RIP (BitVec.ofNat 64 bs.length))))) :
    Verified (flagOp bs bits f) := by
  intro _ _ _ _ _ s h _ hc _
  exact ⟨trivial,_,step s h.armed (h.encodedAt hc) (h.low hc),rfl,
    fixedPart_afterStep_writeFlagsOutputs s bs.length (fun t => f (project t) t.oracle) bits _,
    advancePC h.armed.ready _,rfl,rfl,rfl,.same⟩

theorem move_ok (rex m : UInt8) (hr : RexWPrefix rex.toBitVec) (hm : modrmMod m = 3) :
    Verified (move rex m) := by
  intro _ _ _ _ _ s h _ hc _
  have a := h.armed
  have step := IRQ.Library.X86Proofs.mov_r64_r64_step s a rex m hr hm
    (h.encodedAt hc) (h.low hc)
  refine ⟨trivial,_,step,rfl,rfl,advancePC a.ready _,?_,rfl,rfl,.same⟩
  let r := rmReg rex m
  let v := (Operand.reg (srcReg rex m) : Operand 64).read s
  change Vector.set s.GPR (gprIndex r) (mergeGPR 64 v s.GPR[gprIndex r]) = _
  unfold v
  rw [mergeGPR_64,Operand.read_reg64]
  rfl

theorem imm32_ok (op : UInt8) (v : BitVec 32) (hop : MovImmOpcode op) :
    Verified (imm32 op v) := by
  intro _ _ _ _ _ s h _ hc _
  have a := h.armed
  have step := IRQ.Library.X86Proofs.mov_r32_imm32_step s a op hop v (h.encodedAt hc) (h.low hc)
  exact ⟨trivial,_,step,rfl,rfl,advancePC a.ready _,rfl,rfl,rfl,.same⟩

theorem xor32_ok (m : UInt8) (hm : modrmMod m = 3) : Verified (xor32 m) := by
  intro _ _ _ _ _ s h _ hc _
  have a := h.armed
  have step := IRQ.Library.X86Proofs.xor_r32_r32_step s a m hm (h.encodedAt hc) (h.low hc)
  refine ⟨trivial,_,step,rfl,?_,advancePC a.ready _,rfl,rfl,rfl,.same⟩
  exact fixedPart_afterStep_writeOutputs s 2 (n := 32) (gprNumber 0 0 (modrmRm m))
    (fun t => xorSpec (oracleBit t.oracle) ((Operand.reg (gprNumber 0 0 (modrmRm m))).read t)
      ((Operand.reg (gprNumber 0 0 (modrmReg m))).read t)) 1 (BitVec.add s.RIP 2#64)

theorem add8_ok (rex m : UInt8) (v : BitVec 8) (hr : RexWPrefix rex.toBitVec)
    (hm : modrmMod m = 3) (hu : modrmReg m = 0) : Verified (add8 rex m v) := by
  intro _ _ _ _ _ s h _ hc _
  have a := h.armed
  have step := IRQ.Library.X86Proofs.add_r64_imm8_step s a rex m v hr hm hu
    (h.encodedAt hc) (h.low hc)
  let r := rmReg rex m
  let out := fun t : X86.State Ram => addSpec ((Operand.reg r : Operand 64).read t) (v.signExtend 64)
  have out_eq : out s = addSpec ((project s).reg r) (v.signExtend 64) := by
    unfold out; rw [Operand.read_reg64]; rfl
  refine ⟨trivial,_,step,rfl,fixedPart_afterStep_writeOutputs s 4 r out 0 (BitVec.add s.RIP 4#64),
    advancePC a.ready _,?_,?_,rfl,.same⟩
  · change Vector.set s.GPR (gprIndex r)
      (mergeGPR 64 (out s).1 s.GPR[gprIndex r]) = _
    rw [mergeGPR_64,out_eq]; rfl
  · change (out s).2.store s.RFLAGS = _
    rw [out_eq]; rfl

theorem compare8_ok (rex m : UInt8) (v : BitVec 8) (hr : RexWPrefix rex.toBitVec)
    (hm : modrmMod m = 3) (hu : modrmReg m = 7) : Verified (compare8 rex m v) := by
  intro _ _ _ _ _ s h _ hc _
  have a := h.armed
  have step := IRQ.Library.X86Proofs.cmp_r64_imm8_step s a rex m v hr hm hu
    (h.encodedAt hc) (h.low hc)
  let r := rmReg rex m
  let out := fun t : X86.State Ram => cmpSpec ((Operand.reg r : Operand 64).read t) (v.signExtend 64)
  refine ⟨trivial,_,step,rfl,fixedPart_afterStep_writeFlagsOutputs s 4 out 0 (BitVec.add s.RIP 4#64),
    advancePC a.ready _,rfl,?_,rfl,.same⟩
  change (out s).store s.RFLAGS = _
  unfold out; rw [Operand.read_reg64]; rfl

theorem taken (s : X86.State Ram) (h : IRQ.Quiet s) (yes : Bool) (p q : Addr) :
    Realizes s (afterStep s 2 fun t => branchState t yes p q)
      ⟨if yes then q else p,s.GPR,s.RFLAGS,.none⟩ := by
  cases yes
  · exact ⟨rfl,advancePC h p,rfl,rfl,rfl,.same⟩
  · exact ⟨rfl,rfl,rfl,rfl,rfl,.same⟩

theorem book_branch (s : X86.State Ram) (cc : BitVec 4) (d : BitVec 8) :
    residue (afterStep s 2 fun t => branchState t (condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS))
      (BitVec.add s.RIP 2#64) (BitVec.add (BitVec.add s.RIP 2#64) (d.signExtend 64))) = (jcc cc d).book (erase s) := by
  change _ = residue {afterFetches (beforeFetch (erase s)) 3 with
    Branch_Taken := condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS), Next_IP := BitVec.add s.RIP 2#64}
  cases condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS) <;> rfl

theorem jcc_ok (cc : BitVec 4) (disp : BitVec 8) : Verified (jcc cc disp) := by
  intro _ _ _ _ _ s h _ hc g
  have a := h.armed
  have step := IRQ.Library.X86Proofs.jcc_rel8_step s a cc disp
    (h.encodedAt hc) (h.low hc) (fun hc => h.bounded (g hc))
  exact ⟨trivial,_,step,book_branch s cc disp,taken _ a.ready _ _ _⟩

theorem nop_ok (pre : List UInt8) (am : AddrMode) (hp : ∀ p ∈ pre, NopPrefix p)
    (hl : pre.length ≤ 7) (hv : am.Valid) (hb : am.rexB = 0) (hx : am.rexX = 0) :
    Verified (nop pre am) := by
  intro _ _ _ _ _ s h _ hc _
  have a := h.armed
  have len : (nop pre am).bytes.length = nopMemLen pre am := by
    simp [nop,nopMemLen]; omega
  have step := IRQ.Library.X86Proofs.nop_m_step s a pre hp hl am hv hb hx
    (h.encodedAt hc) (len ▸ (h.low hc))
  exact ⟨trivial,_,step,rfl,rfl,advancePC a.ready _,rfl,rfl,rfl,.same⟩

theorem move32_ok (m : UInt8) (hm : modrmMod m = 3) : Verified (move32 m) := by
  apply assign_ok (.inr rfl)
  intro _ _ s h hc lo
  exact IRQ.Library.X86Proofs.mov_r32_r32_step s h m hm hc lo

theorem imm64_ok (rex op : UInt8) (v : Addr)
    (hr : RexWPrefix rex.toBitVec) (hop : MovImmOpcode op) : Verified (imm64 rex op v) := by
  apply assign_ok (.inl rfl)
  intro _ _ s h hc lo
  exact IRQ.Library.X86Proofs.mov_r64_imm64_step s h rex op hr hop v hc lo

theorem signed32_ok (rex m : UInt8) (v : BitVec 32) (hr : RexWPrefix rex.toBitVec)
    (hm : modrmMod m = 3) (hu : modrmReg m = 0) : Verified (signed32 rex m v) := by
  apply assign_ok (.inl rfl)
  intro _ _ s h hc lo
  exact IRQ.Library.X86Proofs.mov_r64_imm32_step s h rex m hr hm hu v hc lo

theorem lea_ok (rex : UInt8) (r : BitVec 3) (am : AddrMode)
    (hr : RexWPrefix rex.toBitVec) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    Verified (lea rex r am) := by
  apply assign_ok (.inl rfl)
  intro _ _ s h hc lo
  have len : (rex :: 0x8d :: am.modrm r :: am.tail).length = 3 + am.tail.length := by
    simp; omega
  rw [len] at lo ⊢
  have step := IRQ.Library.X86Proofs.lea_r64_step s h rex hr r am hv hx hb hc lo
  rw [effective] at step
  exact step

theorem cmov64_ok (rex : UInt8) (cc : BitVec 4) (m : UInt8)
    (hr : RexWPrefix rex.toBitVec) (hm : modrmMod m = 3) :
    Verified (cmov64 rex cc m) := by
  apply assign_ok (.inl rfl)
  intro _ _ s h hc lo
  have sc := scanContext_rex s.DS (PrefixSegments.ofState s) hr.rexPrefix
  have step := IRQ.Library.X86Proofs.cmov_r_r_step s h [rex]
    (by simpa using hr.rexPrefix.scanPrefix) (by simp)
    64 (.inl rfl) (by rw [sc]; exact hr.operand_size s.DS)
    (by rw [sc]; rfl) (by rw [sc]; rfl) cc m hm hc lo
  simp only [sc,Operand.read_reg64] at step
  exact step

theorem test64_ok (rex m : UInt8) (hr : RexWPrefix rex.toBitVec)
    (hm : modrmMod m = 3) : Verified (test64 rex m) := by
  apply flagOp_ok
  intro _ _ s h hc lo
  have step := IRQ.Library.X86Proofs.test_r64_r64_step s h rex m hr hm hc lo
  simp only [Operand.read_reg64] at step
  exact step

theorem shr64_ok (rex m : UInt8) (v : UInt8) (hr : RexWPrefix rex.toBitVec)
    (hm : modrmMod m = 3) (hu : modrmReg m = 5) : Verified (shr64 rex m v) := by
  apply alu_ok (.inl rfl)
  intro _ _ s h hc lo
  have step := IRQ.Library.X86Proofs.shr_r64_imm8_step s h rex m v hr hm hu hc lo
  simp only [Operand.read_reg64] at step
  exact step

theorem add64_ok (rex m : UInt8) (hr : RexWPrefix rex.toBitVec)
    (hm : modrmMod m = 3) : Verified (add64 rex m) := by
  apply alu_ok (.inl rfl)
  intro _ _ s h hc lo
  have step := IRQ.Library.X86Proofs.add_r64_r64_step s h rex m hr hm hc lo
  simp only [Operand.read_reg64] at step
  exact step

theorem addImm32_ok (rex m : UInt8) (v : BitVec 32) (hr : RexWPrefix rex.toBitVec)
    (hm : modrmMod m = 3) (hu : modrmReg m = 0) : Verified (addImm32 rex m v) := by
  apply alu_ok (.inl rfl)
  intro _ _ s h hc lo
  have step := IRQ.Library.X86Proofs.add_r64_imm32_step s h rex m v hr hm hu hc lo
  simp only [Operand.read_reg64] at step
  exact step

theorem cmpImm32_ok (rex m : UInt8) (v : BitVec 32) (hr : RexWPrefix rex.toBitVec)
    (hm : modrmMod m = 3) (hu : modrmReg m = 7) : Verified (cmpImm32 rex m v) := by
  apply flagOp_ok
  intro _ _ s h hc lo
  have step := IRQ.Library.X86Proofs.cmp_r64_imm32_step s h rex m v hr hm hu hc lo
  simp only [Operand.read_reg64] at step
  exact step

theorem cmp32_ok (m : UInt8) (v : BitVec 8)
    (hm : modrmMod m = 3) (hu : modrmReg m = 7) : Verified (cmp32 m v) := by
  apply flagOp_ok
  intro _ _ s h hc lo
  have step := IRQ.Library.X86Proofs.cmp_r32_imm8_step s h m v hm hu hc lo
  exact step

theorem inc64_ok (rex m : UInt8) (hr : RexWPrefix rex.toBitVec)
    (hm : modrmMod m = 3) (hu : modrmReg m = 0) : Verified (inc64 rex m) := by
  apply alu_ok (.inl rfl)
  intro _ _ s h hc lo
  have step := IRQ.Library.X86Proofs.inc_r64_step s h rex m hr hm hu hc lo
  simp only [Operand.read_reg64] at step
  exact step

theorem inc32_ok (m : UInt8)
    (hm : modrmMod m = 3) (hu : modrmReg m = 0) : Verified (inc32 m) := by
  apply alu_ok (.inr rfl)
  intro _ _ s h hc lo
  have step := IRQ.Library.X86Proofs.inc_r32_step s h m hm hu hc lo
  exact step

theorem or64_ok (rex m : UInt8) (hr : RexWPrefix rex.toBitVec)
    (hm : modrmMod m = 3) : Verified (or64 rex m) := by
  intro _ _ _ _ _ s h _ hc _
  have a := h.armed
  have step := IRQ.Library.X86Proofs.or_r64_r64_step s a rex m hr hm
    (h.encodedAt hc) (h.low hc)
  let r := rmReg rex m
  let out := fun t : X86.State Ram => orSpec (oracleBit t.oracle) ((Operand.reg r : Operand 64).read t)
    ((Operand.reg (srcReg rex m)).read t)
  refine ⟨trivial,_,step,rfl,fixedPart_afterStep_writeOutputs s 3 r out 1 (BitVec.add s.RIP 3#64),
    advancePC a.ready _,?_,?_,rfl,.same⟩
  · change Vector.set s.GPR (gprIndex r)
      (mergeGPR 64 (out (afterFetches (beforeFetch s) 4)).1 s.GPR[gprIndex r]) = _
    unfold out; rw [mergeGPR_64,Operand.read_reg64,Operand.read_reg64]; rfl
  · change (out (afterFetches (beforeFetch s) 4)).2.store s.RFLAGS = _
    unfold out; rw [Operand.read_reg64,Operand.read_reg64]; rfl

theorem shl64_ok (rex m v : UInt8) (hr : RexWPrefix rex.toBitVec)
    (hm : modrmMod m = 3) (hu : modrmReg m = 4) : Verified (shl64 rex m v) := by
  intro _ _ _ _ _ s h _ hc _
  have a := h.armed
  have step := IRQ.Library.X86Proofs.shl_r64_imm8_step s a rex m v hr hm hu
    (h.encodedAt hc) (h.low hc)
  let r := rmReg rex m
  let c := shiftCount 64 v.toBitVec
  let out := fun t : X86.State Ram => shlSpec (StatusFlags.ofRFLAGS t.RFLAGS)
    (oracleBit t.oracle) (shlOracleAF t.oracle c) c ((Operand.reg r : Operand 64).read t)
  refine ⟨trivial,_,step,rfl,fixedPart_afterStep_writeOutputs s 4 r out (shlOracleBits c)
    (BitVec.add s.RIP 4#64),advancePC a.ready _,?_,?_,rfl,.same⟩
  · change Vector.set s.GPR (gprIndex r)
      (mergeGPR 64 (out (afterFetches (beforeFetch s) 5)).1 s.GPR[gprIndex r]) = _
    unfold out; rw [mergeGPR_64,Operand.read_reg64]; rfl
  · change (out (afterFetches (beforeFetch s) 5)).2.store s.RFLAGS = _
    unfold out; rw [Operand.read_reg64]; rfl

theorem cmp64_ok (rex m : UInt8) (hr : RexWPrefix rex.toBitVec)
    (hm : modrmMod m = 3) : Verified (cmp64 rex m) := by
  apply flagOp_ok
  intro _ _ s h hc lo
  have step := IRQ.Library.X86Proofs.cmp_r64_r64_step s h rex m hr hm hc lo
  simp only [Operand.read_reg64] at step
  exact step

theorem nop2_ok : Verified nop2 := by
  intro _ _ _ _ _ s h _ hc _
  have step := IRQ.Library.X86Proofs.nop_66_step s h.armed (h.encodedAt hc) (h.low hc)
  exact ⟨trivial,_,step,rfl,rfl,advancePC h.armed.ready _,rfl,rfl,rfl,.same⟩

theorem move_local (rex m) : Local (move rex m) :=
  local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩)

theorem imm32_local (op v) : Local (imm32 op v) :=
  local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩)

theorem xor32_local (m) : Local (xor32 m) :=
  local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩)

theorem add8_local (rex m v) : Local (add8 rex m v) :=
  local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩)

theorem compare8_local (rex m v) : Local (compare8 rex m v) :=
  local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩)

theorem jcc_local (cc disp) : Local (jcc cc disp) :=
  local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩)

end Form
end Kernel.Proofs.Direct.PrepCert

import Kernel.Proofs.PrepParamsRules

namespace Kernel.Proofs.Direct.PrepParams
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

inductive ReadAction where
  | cmp (v : UInt8)
  | extend (r : BitVec 5)

def ReadAction.eval (op : ReadAction) (x : View) (k : Nat) (b : BitVec 8) : Effect :=
  match op with
  | .cmp v => ⟨x.pc + BitVec.ofNat 64 k,x.regs,(cmpSpec b (v.toBitVec.signExtend 8)).store x.flags,.none⟩
  | .extend r => ⟨x.pc + BitVec.ofNat 64 k,x.put r (b.setWidth 64),x.flags,.none⟩

def ReadStep (bs : List UInt8) (k : Nat) (am : AddrMode) (op : ReadAction) : Prop :=
  ∀ [Bindings] [mm : MemoryModel Ram] [DataModel Ram] (s : X86.State Ram),
    IRQ.Armed s → BytesAt s s.RIP bs → s.RIP.toNat + bs.length ≤ mm.limit →
    DataReadable s (am.addrAt s k) 1 →
    let d := op.eval ⟨s.RIP,s.GPR,s.RFLAGS,s.external⟩ k (memLoad s.external (am.addrAt s k) 8)
    ∃ t : X86.State Ram, X86.Machine.step s = some (.next t) ∧
      residue t = record k .load (fun _ => false) {s with external := ()} ∧
      fixedPart t = fixedPart s ∧ t.RIP = d.pc ∧ t.GPR = d.regs ∧ t.RFLAGS = d.flags ∧
      t.external = s.external ∧ NoPort s.traceEventsRev t.traceEventsRev

private theorem next_ip {s : X86.State Ram} (q : IRQ.Quiet s) (next : Addr) :
    (if !false && !s.Repeat_String_Operation && !s.«MSRLIST::In_Process» then next else s.RIP)
      = next := by rw [q.repeatClear,q.msr]; rfl

theorem read8X_step (rex : UInt8) (r : BitVec 3) (am : AddrMode)
    (hr : RexNoWPrefix rex.toBitVec) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    ReadStep (rex :: 0x0f :: 0xb6 :: am.modrm r :: am.tail)
      (4+am.tail.length) am (.extend (Form.operandReg rex r)) := by
  intro _ _ _ s h hc lo g
  have len : (rex :: 0x0f :: 0xb6 :: am.modrm r :: am.tail).length = 4+am.tail.length := by
    simp; omega
  rw [len] at lo
  have sc := scanContext_rex s.DS (PrefixSegments.ofState s) hr.rexPrefix
  have step := IRQ.Library.X86Proofs.movzx_r_m8_step_data s h [rex]
    (by simpa using hr.rexPrefix.scanPrefix) (by simp) 32 (.inr rfl)
    (by rw [sc]; exact hr.operand_size s.DS)
    (by rw [sc]; rfl) (by rw [sc]; rfl) (by rw [sc]; rfl) r am hv
    (by rw [sc]; exact (AddrContext.rex _ _ am hx hb).toSeg) hc
    lo
    (by rw [sc]; exact g)
  simp only [sc] at step
  exact ⟨_,step,rfl,rfl,next_ip h.ready _,rfl,rfl,rfl,.memory "load"⟩

private theorem compare_step (pre : List UInt8) (am : AddrMode) (v : UInt8)
    (hv : am.Valid) (hp : ∀ p ∈ pre, ScanPrefix p) (hlen : pre.length ≤ 7)
    (ctx : ∀ s : X86.State Ram,
      let c := scanContext s.DS (PrefixSegments.ofState s) pre
      c.address_size = 64 ∧ c.rex2_prefix_present = false ∧ c.lock_prefix_present = false ∧
        SegAddrContext c am ∧ c.seg_prefix_present = false) :
    ReadStep (pre ++ 0x80 :: am.modrm 7 :: (am.tail ++ [v]))
      (pre.length+3+am.tail.length) am (.cmp v) := by
  intro _ _ _ s h hc lo g
  have len : (pre ++ 0x80 :: am.modrm 7 :: (am.tail ++ [v])).length =
      pre.length+3+am.tail.length := by simp; omega
  rw [len] at lo
  obtain ⟨ha,hr,hl,context,hs⟩ := ctx s
  have step := IRQ.Library.X86Proofs.cmp_m8_imm8_step s h pre hp hlen ha hr hl am hv context v hc
    lo
    (by rw [segAddr_of_not hs]; exact g)
  simp only [segAddr_of_not hs] at step
  refine ⟨_,step,rfl,?_,next_ip h.ready _,rfl,rfl,rfl,.memory "load"⟩
  simp only [fixedPart,afterStep,finishStep,writeFlagsOutputs,setFlags,afterFetches,
    beforeFetch,resetStepFields,clearStatusFlags_store,dataAccess]

theorem cmpMemImm8_step (am : AddrMode) (v : UInt8)
    (hv : am.Valid) (hx : am.rexX = 0) (hb : am.rexB = 0) :
    ReadStep (0x80 :: am.modrm 7 :: (am.tail ++ [v])) (3+am.tail.length) am (.cmp v) :=
  compare_step [] am v hv (by simp) (by decide)
    (fun s => ⟨rfl,rfl,rfl,(AddrContext.legacy s.DS am hx hb).toSeg,rfl⟩)

theorem cmpMemImm8X_step (rex : UInt8) (am : AddrMode) (v : UInt8)
    (hr : RexPrefix rex.toBitVec) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    ReadStep (rex :: 0x80 :: am.modrm 7 :: (am.tail ++ [v])) (4+am.tail.length) am (.cmp v) := by
  apply compare_step [rex] am v hv (by simpa using hr.scanPrefix) (by simp)
  intro s
  rw [scanContext_rex s.DS (PrefixSegments.ofState s) hr]
  exact ⟨rfl,rfl,rfl,(AddrContext.rex _ _ am hx hb).toSeg,rfl⟩

end Kernel.Proofs.Direct.PrepParams

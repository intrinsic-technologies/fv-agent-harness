import Kernel.Proofs.NicExecQueueStack
import Kernel.Proofs.NicExecQueueCall

namespace Kernel.Proofs.Direct.NicExec.Queue
open X86 X86.Helpers X86.Machine X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {x : View} {id : BitVec 16}

def txCqRam (m : Ram) := txCqPatchRam (txCqZeroRam m)
def rxCqRam (m : Ram) := rxCqPatchRam (rxCqZeroRam m)

theorem txCq (pc : x.pc = 0x208f24) (sp : x.regs[4] = 0x123fe90)
    (bp : x.regs[5] = 0x123ffd0) :
    GuardCert 16 x (Call 0x208f91 {x with pc := 0x208f81, ram := txCqRam x.ram}) := by
  refine (txCqZero pc bp).bind (m := 8) ?_
  rintro _ rfl
  refine GuardCert.bind (n := 5) (m := 3) (txCqPatch rfl bp) ?_
  rintro _ rfl
  exact txCqCall rfl sp bp

theorem rxCq (pc : x.pc = 0x209030) (sp : x.regs[4] = 0x123fe90)
    (bp : x.regs[5] = 0x123ffd0) :
    GuardCert 16 x (Call 0x20909d {x with pc := 0x20908d, ram := rxCqRam x.ram}) := by
  refine (rxCqZero pc bp).bind (m := 8) ?_
  rintro _ rfl
  refine GuardCert.bind (n := 5) (m := 3) (rxCqPatch rfl bp) ?_
  rintro _ rfl
  exact rxCqCall rfl sp bp

def withId (next : Addr) (id : BitVec 16) (x : View) : View :=
  ⟨next,x.put 0 (id.setWidth 64),x.flags,memStore x.ram 0x123ff68 id⟩

theorem txId (pc : x.pc = 0x208fff) (bp : x.regs[5] = 0x123ffd0)
    (read : memLoad x.ram 0x123fee0 16 = id) :
    GuardCert 2 x (fun y => y = withId 0x20900a id x) := by
  apply GuardCert.atPc pc
  guard_flow_208fff [bp,Form.read16,Form.zeroLoad,read]
  guard_step ip209006 with [bp,NicBar.store16,BitVec.setWidth_setWidth_of_le]
  · direct_guard []
  apply GuardCert.done
  subst id
  rfl

theorem rxId (pc : x.pc = 0x20910b) (bp : x.regs[5] = 0x123ffd0)
    (read : memLoad x.ram 0x123fee0 16 = id) :
    GuardCert 2 x (fun y => y = withId 0x209116 id x) := by
  apply GuardCert.atPc pc
  guard_flow_20910b [bp,Form.read16,Form.zeroLoad,read]
  guard_step ip209112 with [bp,NicBar.store16,BitVec.setWidth_setWidth_of_le]
  · direct_guard []
  apply GuardCert.done
  subst id
  rfl

def txSqRam (m : Ram) :=
  txSqTailRam (memStore (txSqPatchRam (txSqZeroRam m)) 0x123ff68 0#16)

def rxSqRam (m : Ram) :=
  rxSqTailRam (memStore (rxSqPatchRam (rxSqZeroRam m)) 0x123ff68 1#16)

theorem txSq (pc : x.pc = 0x208fab) (sp : x.regs[4] = 0x123fe90)
    (bp : x.regs[5] = 0x123ffd0) (read : memLoad x.ram 0x123fee0 16 = 0) :
    GuardCert 19 x (Call 0x209028 {x with pc := 0x209018, regs := x.put 0 0, ram := txSqRam x.ram}) := by
  refine (txSqZero pc bp).bind (m := 11) ?_
  rintro _ rfl
  refine GuardCert.bind (n := 4) (m := 7) (txSqPatch rfl bp) ?_
  rintro _ rfl
  have slot : memLoad (txSqPatchRam (txSqZeroRam x.ram)) 0x123fee0 16 = 0 := by
    direct_readback [txSqPatchRam,txSqZeroRam]
    exact read
  refine GuardCert.bind (n := 2) (m := 5) (txId rfl bp slot) ?_
  rintro _ rfl
  have bp' : (x.put 0 0)[5] = 0x123ffd0 := by simp [View.put,bp]
  have sp' : (x.put 0 0)[4] = 0x123fe90 := by simp [View.put,sp]
  refine GuardCert.bind (n := 2) (m := 3) (txSqTail rfl bp') ?_
  rintro _ rfl
  exact txSqCall rfl sp' bp'

theorem rxSq (pc : x.pc = 0x2090b7) (sp : x.regs[4] = 0x123fe90)
    (bp : x.regs[5] = 0x123ffd0) (read : memLoad x.ram 0x123fee0 16 = 1) :
    GuardCert 19 x (Call 0x209134 {x with pc := 0x209124, regs := x.put 0 1, ram := rxSqRam x.ram}) := by
  refine (rxSqZero pc bp).bind (m := 11) ?_
  rintro _ rfl
  refine GuardCert.bind (n := 4) (m := 7) (rxSqPatch rfl bp) ?_
  rintro _ rfl
  have slot : memLoad (rxSqPatchRam (rxSqZeroRam x.ram)) 0x123fee0 16 = 1 := by
    direct_readback [rxSqPatchRam,rxSqZeroRam]
    exact read
  refine GuardCert.bind (n := 2) (m := 5) (rxId rfl bp slot) ?_
  rintro _ rfl
  have bp' : (x.put 0 1)[5] = 0x123ffd0 := by simp [View.put,bp]
  have sp' : (x.put 0 1)[4] = 0x123fe90 := by simp [View.put,sp]
  refine GuardCert.bind (n := 2) (m := 3) (rxSqTail rfl bp') ?_
  rintro _ rfl
  exact rxSqCall rfl sp' bp'

end Kernel.Proofs.Direct.NicExec.Queue

import Kernel.Proofs.SlotModel

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def Route (src dst nr : Addr) (cost : Nat) : Prop :=
  ∀ ⦃x : View⦄, x.pc = src → x.regs[8] = nr →
    Cert cost x (fun y => y.pc = dst ∧ y.regs = x.regs ∧ y.ram = x.ram)

variable {a b c r : Addr} {n m : Nat} {cc : BitVec 4} {v : BitVec 8}

theorem Route.trans (fst : Route a b r n) (snd : Route b c r m) : Route a c r (n+m) := by
  intro x ip nr
  apply (fst ip nr).bind
  rintro y ⟨pc,regs,ram⟩
  refine (snd pc (by rw [regs,nr])).weaken ?_
  rintro z ⟨pc',regs',ram'⟩
  exact ⟨pc',regs'.trans regs,ram'.trans ram⟩

theorem compare_short {d : BitVec 8} {taken fall : Addr}
    (cmp : Site a (Form.compare8 0x49 0xf8 v)) (branch : Site b (Form.jcc cc d))
    (next : a+4 = b) (yes : b+2+d.signExtend 64 = taken) (no : b+2 = fall)
    (low : taken.toNat < 2^30)
    (choice : (if condHolds cc (cmpSpec r (v.signExtend 64)) then taken else fall) = c) :
    Route a c r 2 := by
  intro x ip nr
  refine .issue cmp ip trivial fun _ => ?_
  change Cert 1 ⟨x.pc+4,x.regs,(cmpSpec x.regs[8] (v.signExtend 64)).store x.flags,x.ram⟩ _
  rw [ip,nr,next]
  refine Cert.jcc branch taken fall yes no low rfl (.done ⟨?_,rfl,rfl⟩)
  change (if condHolds cc (StatusFlags.ofRFLAGS
    ((cmpSpec r (v.signExtend 64)).store x.flags)) then taken else fall) = c
  rw [StatusFlags.ofRFLAGS_store,choice]

theorem compare_near {d : BitVec 32} {taken fall : Addr}
    (cmp : Site a (Form.compare8 0x49 0xf8 v)) (branch : Site b (Form.jcc32 cc d))
    (next : a+4 = b) (yes : b+6+d.signExtend 64 = taken) (no : b+6 = fall)
    (low : taken.toNat < 2^30)
    (choice : (if condHolds cc (cmpSpec r (v.signExtend 64)) then taken else fall) = c) :
    Route a c r 2 := by
  intro x ip nr
  refine .issue cmp ip trivial fun _ => ?_
  change Cert 1 ⟨x.pc+4,x.regs,(cmpSpec x.regs[8] (v.signExtend 64)).store x.flags,x.ram⟩ _
  rw [ip,nr,next]
  refine Cert.jcc32 branch taken fall yes no low rfl (.done ⟨?_,rfl,rfl⟩)
  change (if condHolds cc (StatusFlags.ofRFLAGS
    ((cmpSpec r (v.signExtend 64)).store x.flags)) then taken else fall) = c
  rw [StatusFlags.ofRFLAGS_store,choice]

theorem test_near {d : BitVec 32} {taken fall : Addr}
    (test : Site a (Form.test64 0x4d 0xc0)) (branch : Site b (Form.jcc32 4 d))
    (next : a+3 = b) (yes : b+6+d.signExtend 64 = taken) (no : b+6 = fall)
    (low : taken.toNat < 2^30)
    (choice : (if r == 0 then taken else fall) = c) :
    Route a c r 2 := by
  intro x ip nr
  refine .issue test ip trivial fun q => ?_
  change Cert 1 ⟨x.pc+3,x.regs,
    (testSpec (oracleBit q.oracle) x.regs[8] x.regs[8]).store x.flags,x.ram⟩ _
  rw [ip,nr,next]
  refine Cert.jcc32 branch taken fall yes no low rfl (.done ⟨?_,rfl,rfl⟩)
  change (if condHolds 4 (StatusFlags.ofRFLAGS
    ((testSpec (oracleBit q.oracle) r r).store x.flags)) then taken else fall) = c
  rw [StatusFlags.ofRFLAGS_store,Direct.Form.test_equal,choice]

end Kernel.Proofs.Direct.SlotModel.SysTransition

import Kernel.Proofs.PrepPciCycle
import Kernel.Proofs.PortCodecCmp

namespace Kernel.Proofs.Direct.PrepPci.Cycle
open X86.Machine X86Proofs Kernel.Spec.World Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {r : Cycle} {x : View} {i : Nat} {w : InitialWorld} {l : Loader}

def setAddr (r : Cycle) (rs : Regs) (v : Addr) : Regs :=
  match r with
  | .restored => rs.set 14 v
  | _ => rs.set 3 v

def copyIndex (r : Cycle) (rs : Regs) : Regs :=
  match r with
  | .restored => rs.set 12 rs[1]
  | _ => rs.set 14 rs[1]

def increment (r : Cycle) (rs : Regs) : Regs :=
  let rs := r.setAddr rs (((r.addr rs).setWidth 32 + 4#32).setWidth 64)
  rs.set 1 (r.index rs + 1#64)

theorem init (ip : x.pc = r.start) :
    PrepCert.Cert w l 2 x (fun y => y.pc = r.head ∧
      y.regs = (r.setAddr x.regs 0x80300014).set 1 0 ∧ y.ram = x.ram) := by
  apply PrepCert.Cert.atPc ip
  cases r
  case' original =>
    refine PrepCert.Cert.issue ip20b415 rfl trivial fun _ => ⟨by change inText 0x20b41a; unfold inText; decide,trivial,?_⟩
    refine PrepCert.Cert.issue ip20b41a rfl trivial fun _ => ⟨by change inText 0x20b41c; unfold inText; decide,trivial,.done ⟨rfl,?_,rfl⟩⟩
  case' sizing =>
    refine PrepCert.Cert.issue ip20b4a3 rfl trivial fun _ => ⟨by change inText 0x20b4a8; unfold inText; decide,trivial,?_⟩
    refine PrepCert.Cert.issue ip20b4a8 rfl trivial fun _ => ⟨by change inText 0x20b4aa; unfold inText; decide,trivial,.done ⟨rfl,?_,rfl⟩⟩
  case' restored =>
    refine PrepCert.Cert.issue ip20b53c rfl trivial fun _ => ⟨by change inText 0x20b542; unfold inText; decide,trivial,?_⟩
    refine PrepCert.Cert.issue ip20b542 rfl trivial fun _ => ⟨by change inText 0x20b544; unfold inText; decide,trivial,.done ⟨rfl,?_,rfl⟩⟩
  case' mapped =>
    refine PrepCert.Cert.issue ip20b5e0 rfl trivial fun _ => ⟨by change inText 0x20b5e5; unfold inText; decide,trivial,?_⟩
    refine PrepCert.Cert.issue ip20b5e5 rfl trivial fun _ => ⟨by change inText 0x20b5e7; unfold inText; decide,trivial,.done ⟨rfl,?_,rfl⟩⟩
  all_goals
    simp only [Effect.apply,Form.xor32,show modrmReg 0xc9 = modrmRm 0xc9 from rfl,Form.xor_self]
  all_goals rfl

theorem guard (ip : x.pc = r.head) :
    PrepCert.Cert w l 3 x (fun y =>
      (y.pc = if (r.copyIndex x.regs)[1] = 5 then r.stop else r.body) ∧
      y.regs = r.copyIndex x.regs ∧ y.ram = x.ram) := by
  apply PrepCert.Cert.atPc ip
  cases r
  case' original =>
    refine PrepCert.Cert.issue ip20b41c rfl trivial fun _ => ⟨by change inText 0x20b41f; unfold inText; decide,trivial,?_⟩
    refine PrepCert.Cert.issue ip20b41f rfl trivial fun _ => ⟨by change inText 0x20b423; unfold inText; decide,trivial,?_⟩
    refine PrepCert.Cert.jcc ip20b423 0x20b44c 0x20b425 rfl rfl
      (by unfold inText; decide) (by unfold inText; decide) rfl (.done ⟨?_,rfl,rfl⟩)
  case' sizing =>
    refine PrepCert.Cert.issue ip20b4aa rfl trivial fun _ => ⟨by change inText 0x20b4ad; unfold inText; decide,trivial,?_⟩
    refine PrepCert.Cert.issue ip20b4ad rfl trivial fun _ => ⟨by change inText 0x20b4b1; unfold inText; decide,trivial,?_⟩
    refine PrepCert.Cert.jcc ip20b4b1 0x20b4da 0x20b4b3 rfl rfl
      (by unfold inText; decide) (by unfold inText; decide) rfl (.done ⟨?_,rfl,rfl⟩)
  case' restored =>
    refine PrepCert.Cert.issue ip20b544 rfl trivial fun _ => ⟨by change inText 0x20b547; unfold inText; decide,trivial,?_⟩
    refine PrepCert.Cert.issue ip20b547 rfl trivial fun _ => ⟨by change inText 0x20b54b; unfold inText; decide,trivial,?_⟩
    refine PrepCert.Cert.jcc ip20b54b 0x20b577 0x20b54d rfl rfl
      (by unfold inText; decide) (by unfold inText; decide) rfl (.done ⟨?_,rfl,rfl⟩)
  case' mapped =>
    refine PrepCert.Cert.issue ip20b5e7 rfl trivial fun _ => ⟨by change inText 0x20b5ea; unfold inText; decide,trivial,?_⟩
    refine PrepCert.Cert.issue ip20b5ea rfl trivial fun _ => ⟨by change inText 0x20b5ee; unfold inText; decide,trivial,?_⟩
    refine PrepCert.Cert.jcc ip20b5ee 0x20b617 0x20b5f0 rfl rfl
      (by unfold inText; decide) (by unfold inText; decide) rfl (.done ⟨?_,rfl,rfl⟩)
  all_goals
    simp only [Effect.apply,Form.compare8,StatusFlags.ofRFLAGS_store,equal_branch,beq_iff_eq]
  all_goals rfl

theorem advance (ip : x.pc = r.adv) :
    PrepCert.Cert w l 2 x (fun y => y.pc = r.cmp ∧ y.regs = r.increment x.regs ∧
      y.ram = x.ram) := by
  apply PrepCert.Cert.atPc ip
  cases r
  case' original =>
    refine PrepCert.Cert.issue ip20b43b rfl trivial fun _ => ⟨by change inText 0x20b43e; unfold inText; decide,trivial,?_⟩
    refine PrepCert.Cert.issue ip20b43e rfl trivial fun _ => ⟨by change inText 0x20b442; unfold inText; decide,trivial,.done ⟨rfl,rfl,rfl⟩⟩
  case' sizing =>
    refine PrepCert.Cert.issue ip20b4c9 rfl trivial fun _ => ⟨by change inText 0x20b4cc; unfold inText; decide,trivial,?_⟩
    refine PrepCert.Cert.issue ip20b4cc rfl trivial fun _ => ⟨by change inText 0x20b4d0; unfold inText; decide,trivial,.done ⟨rfl,rfl,rfl⟩⟩
  case' restored =>
    refine PrepCert.Cert.issue ip20b564 rfl trivial fun _ => ⟨by change inText 0x20b568; unfold inText; decide,trivial,?_⟩
    refine PrepCert.Cert.issue ip20b568 rfl trivial fun _ => ⟨by change inText 0x20b56d; unfold inText; decide,trivial,.done ⟨rfl,rfl,rfl⟩⟩
  case' mapped =>
    refine PrepCert.Cert.issue ip20b606 rfl trivial fun _ => ⟨by change inText 0x20b609; unfold inText; decide,trivial,?_⟩
    refine PrepCert.Cert.issue ip20b609 rfl trivial fun _ => ⟨by change inText 0x20b60d; unfold inText; decide,trivial,.done ⟨rfl,rfl,rfl⟩⟩

variable [Kernel.Proofs.NetworkConfig]

theorem compare (ip : x.pc = r.cmp) (code : Immutable x.ram) (hi : i < 5)
    (idx : r.index x.regs = bump i) :
    PrepCert.Cert w l 2 x (fun y =>
      (y.pc = if x.regs[0].setWidth 32 = (r.table.getD (i+1) 0).toBitVec then r.head else r.stop) ∧
      y.regs = x.regs ∧ y.ram = x.ram) := by
  cases r
  case' original =>
    refine PortCodec.resetCert ip code hi idx ?_
    refine PrepCert.Cert.jcc ip20b44a 0x20b41c 0x20b44c rfl rfl
      (by unfold inText; decide) (by unfold inText; decide) rfl (.done ⟨?_,rfl,rfl⟩)
  case' sizing =>
    refine PortCodec.maskCert ip code hi idx ?_
    refine PrepCert.Cert.jcc ip20b4d8 0x20b4aa 0x20b4da rfl rfl
      (by unfold inText; decide) (by unfold inText; decide) rfl (.done ⟨?_,rfl,rfl⟩)
  case' restored =>
    refine PortCodec.restoredCert ip code hi idx ?_
    refine PrepCert.Cert.jcc ip20b575 0x20b544 0x20b577 rfl rfl
      (by unfold inText; decide) (by unfold inText; decide) rfl (.done ⟨?_,rfl,rfl⟩)
  case' mapped =>
    refine PortCodec.placedCert ip code hi idx ?_
    refine PrepCert.Cert.jcc ip20b615 0x20b5e7 0x20b617 rfl rfl
      (by unfold inText; decide) (by unfold inText; decide) rfl (.done ⟨?_,rfl,rfl⟩)
  all_goals
    simp only [StatusFlags.ofRFLAGS_store,equal_branch,beq_iff_eq]
  all_goals rfl

end Kernel.Proofs.Direct.PrepPci.Cycle

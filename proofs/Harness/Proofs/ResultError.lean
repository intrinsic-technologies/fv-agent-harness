import Harness.Proofs.ResultErrorAppend
import Harness.Proofs.ResultErrorExit

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

namespace JobChannel.HTTPS.Agent.ProcessResults
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared
open _root_.JobChannel.Harness (literal)
open Harness.Spec.Headline
open Overflow

namespace Err
variable {track : Prop} {origin s t u : CPU} {xs ys : Bytes} {ret : Nat} {addr : Word}

def detail (v : Int) : String :=
  if v = -13 then " (permission denied by the kernel)" else
  if v = -1 then " (operation not permitted by the kernel)" else
  if v = -2 then " (no such file or directory)" else ""

private theorem literalCat (a b : String) : literal (a ++ b) = literal a ++ literal b :=
  ByteArray.toList_data_append (l := a.toUTF8) (l' := b.toUTF8)

theorem bytes (xs : Bytes) (name : String) (path : Bytes) (v : Int) :
    xs ++ ResultIO.failure name path v = report xs name path v ++ literal (detail v) := by
  simp only [ResultIO.failure,report,detail,literalCat,List.append_assoc]
  rfl

private theorem explain (lib : Library track) (h : Body track origin s t ret 0x22e4 xs)
    (pos : 0 < xs.length) (flags : ToolsTrace.needed (pcAt ret) = 0)
    (low : (pcAt ret).toNat < memoryLimit Mem)
    (p : ToolsTrace.Cursor callCode t u 0x230f) (eq : gpr u = setReg (gpr t) 6 addr)
    (msg : Message addr ys) :
    ∃ w, ErrorReturn s w ret (xs ++ ys) ∧ (track → Safe origin w) := by
  obtain ⟨a,pa,ea⟩ := step230f p
  have ha := h.args pa (by
    intro x ne
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ne
    simp only [ea,eq,setReg,ite_eq_right ne.1,ite_eq_right ne.2])
  exact detailed lib ha (by rw [ea]; rfl) (by rw [ea,eq]; rfl) msg pos flags low

theorem finish (lib : Library track) (h : Body track origin s t ret 0x22e4 xs)
    (pos : 0 < xs.length) (flags : ToolsTrace.needed (pcAt ret) = 0)
    (low : (pcAt ret).toNat < memoryLimit Mem) :
    ∃ w, ErrorReturn s w ret (xs ++ literal (detail (gpr s 6).toInt)) ∧
      (track → Safe origin w) := by
  obtain ⟨a,pa,ea⟩ := test22e4 h.site.tracked
  rw [h.code] at pa
  by_cases denied : (gpr s 6).toInt = -13
  · rw [ite_eq_left denied] at pa
    obtain ⟨b,pb,eb⟩ := step2308 pa
    rw [ea] at eb
    rw [detail,ite_eq_left denied]
    exact explain lib h pos flags low pb eb Message.access
  rw [ite_eq_right denied] at pa
  obtain ⟨b,pb,eb⟩ := test22ea pa
  rw [ea,h.code] at pb
  by_cases missing : (gpr s 6).toInt = -2
  · rw [ite_eq_left missing] at pb
    obtain ⟨c,pc,ec⟩ := step22ff pb
    obtain ⟨d,pd,ed⟩ := step2306 pc
    rw [ec,eb,ea] at ed
    rw [detail,ite_eq_right denied,ite_eq_right (show (gpr s 6).toInt ≠ -1 by omega),
      ite_eq_left missing]
    exact explain lib h pos flags low pd ed Message.missing
  rw [ite_eq_right missing] at pb
  obtain ⟨c,pc,ec⟩ := test22f0 pb
  rw [eb,ea,h.code] at pc
  by_cases perm : (gpr s 6).toInt = -1
  · rw [ite_eq_left perm] at pc
    obtain ⟨d,pd,ed⟩ := step22f6 pc
    obtain ⟨e,pe,ee⟩ := step22fd pd
    rw [ed,ec,eb,ea] at ee
    rw [detail,ite_eq_right denied,ite_eq_left perm]
    exact explain lib h pos flags low pe ee Message.permission
  rw [ite_eq_right perm] at pc
  have hc := h.args pc (by intro x _; rw [ec,eb,ea])
  rw [detail,ite_eq_right denied,ite_eq_right perm,ite_eq_right missing,
    show literal "" = [] from rfl,List.append_nil]
  exact plain hc pos flags low

theorem invoke (lib : Library track) {a : CPU} {path : Bytes} {name : String} {v : Word}
    (call : ToolsTrace.Pushed s a 0x2270 (pcAt ret))
    (low : (pcAt ret).toNat < memoryLimit Mem)
    (room : ToolsShared.Room s) (depth : 0x103ef0120 ≤ (stackPtr s).toNat)
    (buf : Accum s xs) (msg : Message (gpr s 7) (literal name)) (arg : gpr s 6 = v)
    (data : ToolsArgs.CStringAt s 0x10002c0d0 path) (bound : path.length ≤ 299) :
    ∃ u, ErrorReturn s u ret (xs ++ ResultIO.failure name path v.toInt) ∧
      (track → Safe a u) := by
  obtain ⟨t,h⟩ := appendReport lib call room depth buf msg data bound
  have pos : 0 < (Err.report xs name path (gpr s 6).toInt).length := by
    simp only [Err.report,List.length_append,List.length_singleton]
    omega
  rw [← arg,Err.bytes]
  exact finish lib h pos call.resume low

end Err

theorem errorCall (str : AppendString) (decimal : SignedDecimal) (ch : AppendChar)
    (tail : TailString) : ErrorCall := by
  intro s a ret xs path name v call low room depth buf msg arg data bound
  obtain ⟨t,out,_⟩ := Err.invoke (.basic str decimal ch tail) call low room depth buf msg arg data bound
  exact ⟨t,out⟩

end JobChannel.HTTPS.Agent.ProcessResults

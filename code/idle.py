# Lower the priority of the current process to Idle (Windows); does nothing elsewhere.
# Usage: python idle.py script.py [args...]
import ctypes, runpy, sys, os
try:
    ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(), 0x40)
except Exception:
    pass
sys.argv = sys.argv[1:]
sys.path.insert(0, os.path.dirname(os.path.abspath(sys.argv[0])))
runpy.run_path(sys.argv[0], run_name="__main__")

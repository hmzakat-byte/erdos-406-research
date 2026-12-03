"""Typeset the Markdown chapters using Pandoc and a standard TeX Live installation."""
from pathlib import Path
import subprocess
import tempfile

base = Path(__file__).resolve().parent
header = r"""\documentclass[10pt,a4paper]{article}
\usepackage{amsmath,amssymb,booktabs,array,longtable,calc,geometry,xcolor,hyperref}
\geometry{margin=20mm}
\definecolor{deep}{RGB}{18,78,99}
\hypersetup{colorlinks=true,urlcolor=deep,linkcolor=deep,bookmarksopen=true,bookmarksopenlevel=0,
 pdftitle={Counting powers of two with missing ternary digits},
 pdfauthor={Per Ullberg with Mika (Agent 1, AI) and Nyx (Agent 2, AI)}}
\setlength\parindent{0pt}
\setlength\parskip{5pt plus 1pt}
\setlength\emergencystretch{3em}
\setcounter{secnumdepth}{0}
\renewcommand{\labelitemi}{\(\bullet\)}
\providecommand{\tightlist}{\setlength\itemsep{1pt}\setlength\parskip{0pt}}
\pdfstringdefDisableCommands{\def\color#1{}\def\sffamily{}}
\pagestyle{myheadings}
\markright{\sffamily\small\color{deep} ERD\H OS 406 \quad / \quad COUNTING BOUND \quad / \quad RESEARCH DRAFT}
\raggedbottom
\setcounter{tocdepth}{1}
\begin{document}
"""
def chapter(path):
    s = subprocess.check_output(
        ['pandoc', '-f', 'markdown+tex_math_dollars', '-t', 'latex',
         '--no-highlight', str(path)], text=True)
    for level in ('section', 'subsection'):
        cmd = chr(92) + level + '{'
        s = s.replace(cmd, cmd + r'\color{deep}\sffamily ')
    return s.replace(r'\label{',r'\label{' + path.stem + '-')
def source():
    parts = [chapter(p) for p in sorted((base/'proof').glob('*.md'))]
    parts.insert(1,r'\tableofcontents')
    return header+'\n\\clearpage\n'.join(parts)+r'\end{document}'
if __name__=='__main__':
    with tempfile.TemporaryDirectory() as tmp:
        tex = Path(tmp)/'counting.tex'
        tex.write_text(source(),encoding='utf-8')
        for _ in range(2):
            subprocess.run(['pdflatex','-halt-on-error','-interaction=nonstopmode',
                            tex.name],cwd=tmp,check=True)
        (base/'counting.pdf').write_bytes(tex.with_suffix('.pdf').read_bytes())
